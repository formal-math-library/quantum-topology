import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Lemmas.Export.LinkHom.BaseChange

/-!
# Maps of third moves under a change of coefficients

A chain map of a third Reidemeister move stays one when the coefficients are changed along a ring
map that carries the parameter to the parameter.

## Main results

* `Export.isThirdMoveMap_baseChange`;
* `Export.baseChangeChainMap_comp`, `Export.baseChangeChainMap_id`.
-/

noncomputable section

open CategoryTheory ClarkMorrisonWalker BarNatan

namespace Export

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {ω : Rˣ} {ω' : Sˣ}

/-- The coefficient at an end of the orthogonal layer is carried to that over the other ring. -/
theorem map_endCoefficient (hω : f ω = ω') (h : Equiv.Perm (Fin 3)) (a b c top : Bool) :
    f (Triangle.endCoefficient (R := R) h a b c top ω) =
      Triangle.endCoefficient (R := S) h a b c top ω' := by
  unfold Triangle.endCoefficient Triangle.lowestCoefficient
  split_ifs <;> simp [hω]

/-- The coefficient at the normal state is carried to that over the other ring. -/
theorem map_normalCoefficient (hω : f ω = ω') (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    f (Triangle.normalCoefficient (R := R) h a b c ω) =
      Triangle.normalCoefficient (R := S) h a b c ω' := by
  simp only [Triangle.normalCoefficient, map_mul, map_intCast, map_endCoefficient hω]

/-- A square root of minus one is carried to one. -/
theorem sq_eq_neg_one_map (hω : f ω = ω') (h : (ω : R) ^ 2 = -1) : (ω' : S) ^ 2 = -1 := by
  rw [← hω, ← map_pow, h, map_neg, map_one]

/-- The change of coefficients of a sum of composites. -/
theorem map_sum_comp (hω : f ω = ω') {α : Type*} (s : Finset α) {U V : DisCob R ω}
    {W : α → DisCob R ω} (x : ∀ a, U ⟶ W a) (y : ∀ a, W a ⟶ V) :
    (disCobBaseChange hω).map (∑ a ∈ s, x a ≫ y a) =
      ∑ a ∈ s, (disCobBaseChange hω).map (x a) ≫ (disCobBaseChange hω).map (y a) := by
  rw [Functor.map_sum]
  exact Finset.sum_congr rfl fun a _ => (disCobBaseChange hω).map_comp _ _

section Move

variable {X Y : OrientedTangleDiagram []}

/-- Changed coefficients keep composites of chain maps. -/
theorem baseChangeChainMap_comp (hω : f ω = ω') {Z : OrientedTangleDiagram []}
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (ψ : recordComplex R ω Y ⟶ recordComplex R ω Z) :
    baseChangeChainMap hω (φ ≫ ψ) = baseChangeChainMap hω φ ≫ baseChangeChainMap hω ψ := by
  refine HomologicalComplex.hom_ext _ _ fun i => funext fun p => funext fun q => ?_
  refine Eq.trans ?_ (Mat_.comp_apply ((baseChangeChainMap hω φ).f i)
    ((baseChangeChainMap hω ψ).f i) p q).symm
  exact (congrArg (disCobBaseChange hω).map (Mat_.comp_apply (φ.f i) (ψ.f i) p q)).trans
    (map_sum_comp hω _ _ _)

/-- Changed coefficients keep identities. -/
theorem baseChangeChainMap_id (hω : f ω = ω') :
    baseChangeChainMap hω (𝟙 (recordComplex R ω X)) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => funext fun p => funext fun q => ?_
  by_cases hpq : p = q
  · subst hpq
    exact (congrArg (disCobBaseChange hω).map
      (Mat_.id_apply_self ((recordComplex R ω X).X i) p)).trans
      (((disCobBaseChange hω).map_id _).trans (Mat_.id_apply_self _ p).symm)
  · exact (congrArg (disCobBaseChange hω).map
      (Mat_.id_apply_of_ne ((recordComplex R ω X).X i) p q hpq)).trans
      (((disCobBaseChange hω).map_zero _ _).trans (Mat_.id_apply_of_ne _ p q hpq).symm)

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (Triangle.moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (Triangle.moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (Triangle.moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (Triangle.moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (Triangle.moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (Triangle.moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (Triangle.moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (Triangle.moveSide h a b c true).1 T) J'}

/-- An entry of a map of a third move stays one over the other coefficients. -/
theorem isThirdMoveEntry_map (hω : f ω = ω') {s t x}
    (hx : IsThirdMoveEntry (R := R) (ω := ω) h a b c D T J ν hJ J' ν' hJ' s t x) :
    IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t ((disCobBaseChange hω).map x) := by
  have zero : x = 0 → (disCobBaseChange hω).map x = 0 := by
    rintro rfl
    exact (disCobBaseChange hω).map_zero _ _
  have minimal : ∀ k, IsMinimalMultiple D T J ν hJ J' ν' hJ' k s t x →
      IsMinimalMultiple D T J ν hJ J' ν' hJ' (f k) s t ((disCobBaseChange hω).map x) := by
    rintro k ⟨_, ⟨ho, hp, mate, hs, hm, hY, rfl⟩, rfl⟩
    exact ⟨_, ⟨ho, hp, mate, hs, hm, hY, disCobBaseChange_ofSurface hω _⟩,
      disCobBaseChange_smul hω _ _⟩
  have disc : (∃ (k : R) (y : _), IsDiscSurface D T J ν hJ J' ν' hJ' s t y ∧ x = k • y) →
      ∃ (k : S) (y : _), IsDiscSurface D T J ν hJ J' ν' hJ' s t y ∧
        (disCobBaseChange hω).map x = k • y := by
    rintro ⟨k, _, ⟨ho, Y, hd, hj, hY, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨ho, Y, hd, hj, hY, disCobBaseChange_ofSurface hω _⟩, disCobBaseChange_smul hω _ _⟩
  dsimp only [IsThirdMoveEntry] at hx ⊢
  split_ifs at hx ⊢
  all_goals first
    | exact zero hx
    | exact disc hx
    | exact hx.imp zero (.imp (.imp' f minimal) disc)
    | skip
  · obtain ⟨k, hk, hk', hx⟩ := hx
    exact ⟨f k, hk.map f, fun e => (congrArg f (hk' e)).trans (map_normalCoefficient hω h a b c),
      minimal k hx⟩
  · obtain ⟨k, hk, hx⟩ := hx
    exact ⟨f k, hk.map f, minimal k hx⟩

/-- A map of a third move stays one over the other coefficients. -/
theorem isThirdMoveMap_baseChange (hω : f ω = ω')
    {φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}
    (hφ : IsThirdMoveMap h a b c φ) : IsThirdMoveMap h a b c (baseChangeChainMap hω φ) := by
  obtain ⟨h2, φ₀, ⟨H⟩, hφ₀⟩ := hφ
  refine ⟨sq_eq_neg_one_map hω h2, baseChangeChainMap hω φ₀, ⟨baseChangeHomotopy hω H⟩,
    fun s t => ?_⟩
  rw [chainEntry_baseChangeChainMap]
  exact isThirdMoveEntry_map hω (hφ₀ s t)

end Move

end Export

end
