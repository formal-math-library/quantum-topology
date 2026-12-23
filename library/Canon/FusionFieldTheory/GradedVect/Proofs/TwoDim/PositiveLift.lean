/-
An oriented theory of surfaces moved over a theory of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveCap
import Canon.Lemmas.InfinityCat.KanFibrewise
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# An oriented theory over a theory of curves

The vertices of oriented theories map to the homotopy fibre product of the restriction of theories
of the plane with the theories without colours, over the restriction along the oriented products.
Both projections to theories of curves are fibrations, so when the vertex of `W` shares a component
with a cap `v` over a theory `u`, some theory in the component of `W` has on a part of
the oriented bordisms as large as the products any prescribed value over `u`, and has its vertex in
the component of `v` in the fibre over `u`.

## Main definitions

* `FusionFieldTheory.TwoDim.positiveVertices`: the vertices of all oriented theories.

## Main results

* `FusionFieldTheory.TwoDim.exists_positiveLift`: the theory over `u`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast colouredFields Directions)

noncomputable section

namespace FusionFieldTheory.TwoDim

open RotationSphere
open Extension (Signs frameAt orientedProduct)

/-- An edge from the image of a vertex to another can be moved over a degenerate edge, by moving
the vertex along a fibration. -/
theorem exists_edge_over_of_π₀ {E T B : SSet.{0}} [SSet.KanComplex T] {p : E ⟶ B} {π : T ⟶ B}
    [Fibration p] [Fibration π] {f : E ⟶ T} (w : f ≫ π = p) (x : E _⦋0⦌) (z : T _⦋0⦌)
    (h : SSet.π₀.mk (f.app _ x) = SSet.π₀.mk z) :
    ∃ (y : E _⦋0⦌) (e : T _⦋1⦌), SSet.π₀.mk y = SSet.π₀.mk x ∧ p.app _ y = π.app _ z ∧
      T.δ 1 e = f.app _ y ∧ T.δ 0 e = z ∧ π.app _ e = B.σ 0 (π.app _ z) := by
  obtain ⟨ε⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (K := T) h
  have hw : ∀ {n} (a : E _⦋n⦌), π.app _ (f.app _ a) = p.app _ a := fun a ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app w _) a
  obtain ⟨l, hl, hl'⟩ := InfinityCat.exists_edge_of_fibration p x (π.app _ ε.edge)
    ((SSet.δ_naturality_apply π 1 ε.edge).symm.trans
      ((congrArg (π.app _) ε.src_eq).trans (hw x)))
  obtain ⟨R, hR, hRπ⟩ := InfinityCat.exists_two_simplex_of_fibration π 0
    ![ε.edge, ε.edge, f.app _ l] (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first
          | exact absurd rfl hj
          | exact absurd rfl hk
          | exact absurd hjk (by decide)
          | skip
      exact ε.src_eq.trans ((congrArg (f.app _) hl).symm.trans
        (SSet.δ_naturality_apply f 1 l)))
    (B.σ 1 (π.app _ ε.edge)) (by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
      · exact (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans
          (hl'.symm.trans (hw l).symm))
  have hy : p.app _ (E.δ 0 l) = π.app _ z := by
    rw [SSet.δ_naturality_apply, hl', ← SSet.δ_naturality_apply, ε.tgt_eq]
  refine ⟨E.δ 0 l, T.δ 0 R, (SSet.π₀.sound (SSet.Edge.mk l hl rfl)).symm, hy, ?_, ?_, ?_⟩
  · rw [← InfinityCat.δ_zero_comp_δ_two, hR 2 (by decide)]
    exact (SSet.δ_naturality_apply f 0 l).symm
  · rw [← InfinityCat.δ_zero_comp_δ_one, hR 1 (by decide)]
    exact ε.tgt_eq
  · rw [SSet.δ_naturality_apply, hRπ]
    exact (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (B.σ 0) ((SSet.δ_naturality_apply π 0 ε.edge).symm.trans
        (congrArg (π.app _) ε.tgt_eq)))

section Fibre

variable {Y Z R : SSet.{0}} (f : Y ⟶ R) (c : Z ⟶ R)

/-- A map into the homotopy fibre product which stays over `z` lands in the fibre over `z`. -/
theorem exists_fibreInclusion {A : SSet.{0}} (t : A ⟶ hoPullback f c) (z : Z _⦋0⦌)
    (ht : t ≫ hoPullback.snd f c = SSet.const z) :
    ∃ t', t' ≫ fibreInclusion f c z = t := by
  refine ⟨hoPullback.mk (t ≫ hoPullback.fst f c)
    (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))))
    (t ≫ hoPullback.path f c) ?_ ?_, hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hoPullback.condition₀, ← Category.assoc]
  · rw [Category.assoc, ← hoPullback.condition₁, reassoc_of% ht, SSet.const_comp, SSet.const_comp,
      ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
  all_goals simp [fibreInclusion, ht, SSet.comp_const]

/-- The fibre over `z` injects into the homotopy fibre product. -/
theorem mono_fibreInclusion (z : Z _⦋0⦌) : Mono (fibreInclusion f c z) := by
  constructor
  intro A a b h
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · simpa [fibreInclusion] using congrArg (· ≫ hoPullback.fst f c) h
  · simpa [fibreInclusion] using congrArg (· ≫ hoPullback.path f c) h

/-- An edge over the degenerate edge of `z` joins vertices of the fibre over `z`. -/
theorem π₀_mk_fibre_eq_of_edge {z : Z _⦋0⦌}
    (v v' : (hoPullback f (SSet.const (c.app (op ⦋0⦌) z) : Δ[0] ⟶ R)) _⦋0⦌)
    (e : (hoPullback f c) _⦋1⦌)
    (h₁ : (hoPullback f c).δ 1 e = (fibreInclusion f c z).app _ v)
    (h₀ : (hoPullback f c).δ 0 e = (fibreInclusion f c z).app _ v')
    (he : (hoPullback.snd f c).app _ e = Z.σ 0 z) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  have := mono_fibreInclusion f c z
  obtain ⟨t, ht⟩ := exists_fibreInclusion f c (SSet.yonedaEquiv.symm e) z (by
    rw [SSet.yonedaEquiv_symm_comp, he]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun k ↦ Z.map k z) (Subsingleton.elim _ _))
  have hi : Function.Injective ((fibreInclusion f c z).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  have hd : ∀ i, (fibreInclusion f c z).app _
      ((hoPullback f (SSet.const (c.app (op ⦋0⦌) z) : Δ[0] ⟶ R)).δ i (SSet.yonedaEquiv t)) =
        (hoPullback f c).δ i e := fun i ↦ by
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, ht, Equiv.apply_symm_apply]
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv t) (hi ((hd 1).trans h₁))
    (hi ((hd 0).trans h₀)))

end Fibre

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **The vertices of oriented theories**: the pullbacks along the positive frames, with the paths
of moved lengths, over the pullbacks along the oriented products. -/
def positiveVertices :
    coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C) ⟶
      hoPullback (restrictFields C) (forgetColourTheory C) :=
  hoPullback.mk (coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _)
    (coherentNat.precomp orientedProduct _)
    (MonoidalClosed.curry ((β_ _ _).hom ≫ coherentNat.pair lengthPairing map_lengthPairing _))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, lift_braiding_hom_assoc,
        lift_const_pair lengthPairing map_lengthPairing _
          (fieldProduct ≫ frameAt (QuotientGroup.mk 1 : Signs 2)) fun d ↦ ι₀_lengthPairing d,
        coherentNat.precomp_comp]
      rfl)
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, lift_braiding_hom_assoc,
        lift_const_pair lengthPairing map_lengthPairing _
          (RotationSphere.forgetColour ≫ orientedProduct) fun d ↦ ι₁_lengthPairing d,
        coherentNat.precomp_comp]
      rfl)

variable {C}

/-- The vertex of one oriented theory is its cap. -/
theorem positiveVertices_app
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌) :
    (positiveVertices C).app (op ⦋0⦌) W =
      (fibreInclusion (restrictFields C) (forgetColourTheory C) _).app (op ⦋0⦌)
        (positiveCap W) := by
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, positiveCap,
    Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, positiveVertices]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [Category.assoc, fibreInclusion, hoPullback.mk_fst, hoPullback.map_fst,
      Category.comp_id]
    rw [SSet.const_comp]
  · simp only [Category.assoc, fibreInclusion, hoPullback.mk_snd, hoPullback.map_snd]
    rw [SSet.const_comp, ← Category.assoc, hoPullback.mk_snd, Category.id_comp]
  · simp only [Category.assoc, fibreInclusion, hoPullback.mk_path, hoPullback.map_path,
      CategoryTheory.Functor.map_id, Category.comp_id, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    rw [coherentNat.restrict, ← Category.assoc, ← Category.assoc (fst _ _)]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const])
      (by simp))

/-- **An oriented theory over a theory of curves.** Let a part of the oriented bordisms contain
the products of curves so that restriction to them is a weak equivalence. If the vertex of `W`
shares a component with the cap `v` over `u`, some theory in the component of `W` has a prescribed
value `x` over `u` on the part and its vertex in the component of `v` over `u`. -/
theorem exists_positiveLift (hC : IsSymmetricMonoidalComplete C)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (v : (fieldsFibre C u) _⦋0⦌)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (h : SSet.π₀.mk ((fibreInclusion (restrictFields C) (forgetColourTheory C) _).app (op ⦋0⦌)
        (positiveCap W)) =
      SSet.π₀.mk ((fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v))
    {T : CobordismLow.Local.Diagram 2} (j : T ⟶ fieldBord (structureClassType 2 (Signs 2))) [Mono j]
    (k : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ T) [Mono k] (hk : k ≫ j = orientedProduct)
    (hq : HigherCat.IsWeakEquivalence (coherentNat.precomp k (Functor.uncurry.obj C)))
    (x : (coherentNat T (Functor.uncurry.obj C)) _⦋0⦌)
    (hx : (coherentNat.precomp k (Functor.uncurry.obj C)).app (op ⦋0⦌) x = u) :
    ∃ (W' : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj C)) _⦋0⦌) (v' : (fieldsFibre C u) _⦋0⦌),
      SSet.π₀.mk W' = SSet.π₀.mk W ∧
        (coherentNat.precomp j (Functor.uncurry.obj C)).app (op ⦋0⦌) W' = x ∧
        (fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v' =
          (positiveVertices C).app (op ⦋0⦌) W' ∧
        SSet.π₀.mk v' = SSet.π₀.mk v := by
  let G := Functor.uncurry.obj C
  have hK : ∀ d, SSet.KanComplex (G.obj d) := fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (structureClassType 2 (Signs 2))) hK
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) hK
  have := Bridge.kanComplex_coherentNat T hK
  have := kanComplex_hoPullback (restrictFields C) (forgetColourTheory C)
  have := fibration_hoPullback_snd (restrictFields C) (forgetColourTheory C)
  have := Bridge.fibration_precomp j hK
  have := Bridge.fibration_precomp k hK
  let p := coherentNat.precomp j G
  let q := coherentNat.precomp k G
  have hpq : p ≫ q = coherentNat.precomp orientedProduct G :=
    (coherentNat.precomp_comp _ _ _).symm.trans (congrArg (coherentNat.precomp · G) hk)
  have hsnd : ∀ (u' : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) G) _⦋0⦌)
      (a : (fieldsFibre C u') _⦋0⦌), (hoPullback.snd _ _).app _
        ((fibreInclusion (restrictFields C) (forgetColourTheory C) u').app _ a) = u' :=
      fun u' a ↦ by
    rw [← NatTrans.comp_app_apply, fibreInclusion, hoPullback.map_snd, SSet.comp_const]
    change (coherentNat _ G).map (⦋0⦌.const ⦋0⦌ 0).op u' = u'
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  have : Fibration (p ≫ q) := inferInstance
  obtain ⟨y, e, hy, hyu, he₁, he₀, he⟩ := exists_edge_over_of_π₀ (f := positiveVertices C)
    (π := hoPullback.snd (restrictFields C) (forgetColourTheory C)) (p := p ≫ q)
    (by rw [positiveVertices, hoPullback.mk_snd, hpq]) W
    ((fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v)
    (by rw [positiveVertices_app]; exact h)
  rw [hsnd] at hyu he
  obtain ⟨d, hd⟩ := SSet.exists_edge_of_rlp ((Bridge.isWeakEquivalence_iff _).2 hq).rlp_of_fibration
    ((SSet.Edge.id u).ofEq hx.symm ((NatTrans.comp_app_apply p q _ y).symm.trans hyu).symm :
      SSet.Edge (q.app _ x) (q.app _ (p.app _ y)))
  obtain ⟨l, hl, hl'⟩ := Canon.exists_lift_edge p y 0 d.edge d.tgt_eq
  have hW : p.app _ ((coherentNat _ G).δ 1 l) = x := by
    rw [SSet.δ_naturality_apply, hl']
    exact d.src_eq
  have hqd : (p ≫ q).app _ l = (coherentNat _ G).σ 0 u := by
    rw [NatTrans.comp_app_apply, hl', hd]
    rfl
  let ℓ := (positiveVertices C).app _ l
  have hℓ : (hoPullback.snd _ _).app _ ℓ = (coherentNat _ G).σ 0 u := by
    rw [← NatTrans.comp_app_apply, positiveVertices, hoPullback.mk_snd, ← hpq]
    exact hqd
  have hℓ₀ : (hoPullback (restrictFields C) (forgetColourTheory C)).δ 0 ℓ =
      (positiveVertices C).app _ y := by
    rw [← SSet.δ_naturality_apply, hl]
  have key : ∀ b : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌,
      (hoPullback.snd _ _).app _ b = u →
        ∃ b' : (fieldsFibre C u) _⦋0⦌,
          (fibreInclusion (restrictFields C) (forgetColourTheory C) u).app _ b' = b := fun b hb ↦ by
    obtain ⟨t, ht⟩ := exists_fibreInclusion _ _ (SSet.yonedaEquiv.symm b) u (by
      rw [SSet.yonedaEquiv_symm_comp, hb, SSet.yonedaEquiv_symm_zero])
    exact ⟨SSet.yonedaEquiv t, by rw [← SSet.yonedaEquiv_comp, ht, Equiv.apply_symm_apply]⟩
  obtain ⟨vy, hvy⟩ := key ((positiveVertices C).app _ y) (by
    rw [← NatTrans.comp_app_apply, positiveVertices, hoPullback.mk_snd, ← hpq]
    exact hyu)
  obtain ⟨v', hv'⟩ := key ((positiveVertices C).app _ ((coherentNat _ G).δ 1 l)) (by
    rw [← NatTrans.comp_app_apply, positiveVertices, hoPullback.mk_snd, ← hpq,
      NatTrans.comp_app_apply, hW]
    exact hx)
  refine ⟨_, v', ((SSet.π₀.sound (SSet.Edge.mk l rfl hl)).trans hy), hW, hv', ?_⟩
  exact (π₀_mk_fibre_eq_of_edge _ _ v' vy ℓ
      ((SSet.δ_naturality_apply _ 1 l).symm.trans hv'.symm) (hℓ₀.trans hvy.symm) hℓ).trans
    (π₀_mk_fibre_eq_of_edge _ _ vy v e (he₁.trans hvy.symm) he₀ he)

end FusionFieldTheory.TwoDim
