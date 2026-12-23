import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctorEnds
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellObject
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageMorita
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.DiagramSegal
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringPoint

/-!
# Equivalences at the ends of an edge lift to strings

Strings of length `1` starting at the two vertices of a diagram on an edge over one point are, up to
isomorphism, the restrictions of one that starts at that diagram and is invertible.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k]

namespace moritaCondition

variable {P : Type} [Preorder P]

/-- Morphisms between canonical diagrams with isomorphic components at the point are isomorphic. -/
theorem exists_iso_of_component {L L' M M' : (moritaCondition k).Obj 1 P} (h : L = M) (h' : L' = M')
    (F : LevelHom L.1 L'.1) (G : LevelHom M.1 M'.1)
    {H : CollageHom (M.1.collage (fullColour 1)) (M'.1.collage (fullColour 1))}
    (hH : HEq (F.hom (fullColour 1)) H) (e : H ≅ G.hom (fullColour 1)) :
    ∃ G' : LevelHom L.1 L'.1, HEq G' G ∧ Nonempty (F ≅ G') := by
  subst h h'
  cases eq_of_heq hH
  refine ⟨G, HEq.rfl, ?_⟩
  obtain ⟨B, hB, rfl⟩ : ∃ B hB, L = ofCollage B hB := ⟨_, _, eq_ofCollage L⟩
  obtain ⟨B', hB', rfl⟩ : ∃ B hB, L' = ofCollage B hB := ⟨_, _, eq_ofCollage L'⟩
  exact ⟨(LevelHom.atPoint B B').preimageIso e⟩

/-- A morphism between diagrams on one point all of whose functors at the point are equivalences
has equivalences at every colour. -/
theorem isEquivalence_app {L L' : (moritaCondition k).Obj 1 P} (F : LevelHom L.1 L'.1)
    (hF : ∀ i j h, ((F.hom (fullColour 1)).app i j h).IsEquivalence) (S : Fin 1 → Bool) (i j : P)
    (h : i ≤ j) : ((F.hom S).app i j h).IsEquivalence := by
  obtain ⟨B, hB, rfl⟩ : ∃ B hB, L = ofCollage B hB := ⟨_, _, eq_ofCollage L⟩
  obtain ⟨B', hB', rfl⟩ : ∃ B hB, L' = ofCollage B hB := ⟨_, _, eq_ofCollage L'⟩
  let u : F ≅ LevelHom.ofCollageHom (F.hom (fullColour 1)) :=
    (LevelHom.atPoint B B').preimageIso (Iso.refl _)
  have : (((LevelHom.ofCollageHom (F.hom (fullColour 1))).hom S).app i j h).IsEquivalence := by
    change ((UnitVect.colourHom (F.hom (fullColour 1)) (S 0)).app i j h).IsEquivalence
    cases S 0
    · exact inferInstanceAs (𝟭 _).IsEquivalence
    · exact hF i j h
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (LevelString.cellIso u S h).symm this

end moritaCondition

/-- A collage on `[1]` is a diagram of the Morita 3-category when its two ends are. -/
theorem Collage.isMoritaDiagram_of_ends (E : CollageData k ⦋1⦌)
    (h : ∀ i, (E.pullback (SimplexCategory.const ⦋0⦌ _ i)).IsMoritaDiagram) :
    E.IsMoritaDiagram := by
  refine Collage.isMoritaDiagram_of_ne _ (fun i ↦ (h i).rigid 0) fun {i j l} h h' hij hjl ↦ ?_
  exfalso
  have hij' : i.val < j.val := lt_of_le_of_ne h fun e ↦ hij (Fin.ext e)
  have hjl' : j.val < l.val := lt_of_le_of_ne h' fun e ↦ hjl (Fin.ext e)
  exact absurd l.isLt (by simp only [SimplexCategory.len_mk]; omega)

/-- Constant strings are, up to isomorphism, all strings of length `0`. -/
theorem LevelCondition.nonempty_iso_constString {C : LevelCondition k} {m : ℕ} {P : Type}
    [Preorder P] (x : C.StringCat m P (Fin 1)) :
    Nonempty (constString (R := Fin 1) (x.1 0) ≅ x) := by
  obtain ⟨V, s⟩ := x
  obtain ⟨L, rfl⟩ : ∃ L, V = fun _ ↦ L := ⟨V 0, funext fun β ↦ by rw [Subsingleton.elim β 0]⟩
  obtain ⟨i⟩ := LevelString.nonempty_iso_of_subsingleton (LevelString.const L.1) s
  exact ⟨(C.stringIncl _).mapIso i⟩

namespace moritaStrings

/-- Strings starting at the vertices of a diagram on an edge over one point lift to an invertible
string starting at it. -/
theorem exists_lift_invertible (x : (moritaStrings k).cat 1 1 0)
    (e : Fin 2 → (moritaStrings k).cat 1 0 1)
    (he : ∀ i, Nonempty (((moritaStrings k).restrB 1 0 (SimplexCategory.δ 1)).obj (e i) ≅
      ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 0).obj x)) :
    ∃ f : (moritaStrings k).cat 1 1 1,
      IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
      Nonempty (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj f ≅ x) ∧
      ∀ i, Nonempty (((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj f ≅ e i) := by
  have hv : ∀ i, (e i).1 0 = (x.1 0).pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom :=
    fun i ↦ (congrFun (LevelCondition.fst_eq (C := moritaCondition k) (he i).some.hom) 0)
  have hc : ∀ i, ((e i).1 0).1.collage (fullColour 1) =
      ((x.1 0).1.collage (fullColour 1)).restrict (SimplexCategory.δ i).toOrderHom :=
    fun i ↦ congrArg (fun L : (moritaCondition k).Obj 1 _ ↦ L.1.collage (fullColour 1)) (hv i)
  let E : CollageData k ⦋1⦌ := (x.1 0).1.collage (fullColour 1)
  let U : Fin 2 → CollageData k ⦋0⦌ := fun j ↦
    ((e (![1, 0] j)).1 1).1.collage (fullColour 1)
  have hK : ∀ i, ∃ K : CollageHom (E.pullback (SimplexCategory.δ i))
      (((e i).1 1).1.collage (fullColour 1)),
      HEq K (((e i).2.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)) := fun i ↦ by
    have key : ∀ (A : CollageData k ⦋0⦌) (K₀ : CollageHom A (((e i).1 1).1.collage (fullColour 1))),
        A = E.pullback (SimplexCategory.δ i) →
        ∃ K : CollageHom (E.pullback (SimplexCategory.δ i))
          (((e i).1 1).1.collage (fullColour 1)), HEq K K₀ := by
      rintro A K₀ rfl
      exact ⟨K₀, HEq.rfl⟩
    exact key _ _ (hc i)
  choose K hK using hK
  have hH : ∀ j, ∃ Hj : CollageHom (E.pullback (SimplexCategory.const ⦋0⦌ _ j)) (U j),
      HEq Hj (K (![1, 0] j)) := fun j ↦ by
    have key : ∀ (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌), SimplexCategory.δ (![1, 0] j) = f →
        ∃ Hj : CollageHom (E.pullback f) (U j), HEq Hj (K (![1, 0] j)) := by
      rintro f rfl
      exact ⟨_, HEq.rfl⟩
    refine key _ ?_
    fin_cases j
    exacts [SimplexCategory.δ_one_eq_const, SimplexCategory.δ_zero_eq_const]
  choose H hH using hH
  obtain ⟨E', F, hF, hends⟩ := Collage.exists_lift_edge E U H
  have hE' : E'.IsMoritaDiagram := Collage.isMoritaDiagram_of_ends E' fun j ↦ by
    rw [(hends j).1]
    exact ((e _).1 1).2.1.isMoritaDiagram _
  obtain ⟨G, hG⟩ := moritaCondition.exists_levelHom (x.1 0) (moritaCondition.ofCollage E' hE') F
  refine ⟨(LevelCondition.homString (C := moritaCondition k) (x.1 0)
    (moritaCondition.ofCollage E' hE')).obj G, ?_, ?_, fun i ↦ ?_⟩
  · have hG' : ∀ S a b h, ((G.hom S).app a b h).IsEquivalence :=
      moritaCondition.isEquivalence_app G (hG ▸ hF)
    exact ⟨LevelCondition.exists_right_inverse (C := moritaCondition k) _ hG',
      LevelCondition.exists_left_inverse (C := moritaCondition k) _ hG'⟩
  · exact ⟨eqToIso (LevelCondition.homString_source (C := moritaCondition k) G) ≪≫
      (LevelCondition.nonempty_iso_constString (C := moritaCondition k) x).some⟩
  · have hi : ∃ (M : CollageHom (E.pullback (SimplexCategory.δ i))
        (((e i).1 1).1.collage (fullColour 1))),
        E'.pullback (SimplexCategory.δ i) = ((e i).1 1).1.collage (fullColour 1) ∧
          HEq (F.pullback (SimplexCategory.δ i)) M ∧ Nonempty (M ≅ K i) := by
      fin_cases i
      · have hk : ∀ (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌),
            f = SimplexCategory.const ⦋0⦌ _ 1 → ∀ (K' : CollageHom (E.pullback f) (U 1)),
            HEq K' (H 1) → ∃ (M : CollageHom (E.pullback f) (U 1)),
              E'.pullback f = U 1 ∧ HEq (F.pullback f) M ∧ Nonempty (M ≅ K') := by
          rintro f rfl K' hK'
          cases eq_of_heq hK'
          obtain ⟨e₁, M, e₂, e₃⟩ := hends 1
          exact ⟨M, e₁, e₂, e₃⟩
        exact hk _ SimplexCategory.δ_zero_eq_const (K 0) (hH 1).symm
      · have hk : ∀ (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌),
            f = SimplexCategory.const ⦋0⦌ _ 0 → ∀ (K' : CollageHom (E.pullback f) (U 0)),
            HEq K' (H 0) → ∃ (M : CollageHom (E.pullback f) (U 0)),
              E'.pullback f = U 0 ∧ HEq (F.pullback f) M ∧ Nonempty (M ≅ K') := by
          rintro f rfl K' hK'
          cases eq_of_heq hK'
          obtain ⟨e₁, M, e₂, e₃⟩ := hends 0
          exact ⟨M, e₁, e₂, e₃⟩
        exact hk _ SimplexCategory.δ_one_eq_const (K 1) (hH 0).symm
    obtain ⟨M, hEi, hM, ⟨iM⟩⟩ := hi
    have key : ∀ (A : CollageData k ⦋0⦌) (K₀ : CollageHom A (((e i).1 1).1.collage (fullColour 1))),
        A = E.pullback (SimplexCategory.δ i) → HEq (K i) K₀ →
        ∃ M₀ : CollageHom A (((e i).1 1).1.collage (fullColour 1)),
          HEq M₀ M ∧ Nonempty (M₀ ≅ K₀) := by
      rintro A K₀ rfl hK₀
      cases eq_of_heq hK₀
      exact ⟨M, HEq.rfl, ⟨iM⟩⟩
    obtain ⟨M₀, hM₀, ⟨iM₀⟩⟩ := key _ _ (hc i) (hK i)
    have h' : (moritaCondition.ofCollage E' hE').pullback (ColourMap.id 1)
        (SimplexCategory.δ i).toOrderHom = (e i).1 1 :=
      (moritaCondition.pullback_ofCollage E' hE' _ (hE'.pullback (SimplexCategory.δ i))).trans
        ((Subtype.ext (congrArg LevelData.ofCollage hEi)).trans
          (moritaCondition.eq_ofCollage ((e i).1 1)).symm)
    obtain ⟨G', hG', ⟨iG⟩⟩ := moritaCondition.exists_iso_of_component (hv i).symm h'
      (G.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      ((e i).2.map (Fin.zero_le (1 : Fin 2))) (H := M₀)
      ((heq_of_eq (congrArg (fun t ↦ CollageHom.restrict t (SimplexCategory.δ i).toOrderHom)
        hG)).trans (hM.trans hM₀.symm)) iM₀
    refine ⟨eqToIso (LevelCondition.restrictStrings_homString (C := moritaCondition k) G
      (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ≪≫ (LevelCondition.nonempty_iso_of_vertices
        (C := moritaCondition k) ?_ iG rfl rfl HEq.rfl hG'.symm).some⟩
    funext β
    fin_cases β
    · exact (hv i).symm
    · exact h'

end moritaStrings

end Canon

end
