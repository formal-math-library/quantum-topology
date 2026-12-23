/-
The bordism category in terms of bordisms without collars.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Checks.BordismB.Gluing

/-!
# The bordism category of Carqueville and Runkel

The morphisms of the bordism category are classes of collared bordisms.  Here they are described
by the bordisms of the source, which have parametrised boundary and no collars: every such bordism
represents a morphism, and identities, composition, disjoint union and braiding are what the source
says about representatives.

## Main definitions

* `Checks.UncollaredBordism.toHom V`: the morphism which the bordism `V` represents.
* `Checks.UncollaredBordism.IsCylinder φ V`: the bordism `V` is the cylinder of the diffeomorphism
  `φ`, (2.17) of the source.
* `Checks.UncollaredBordism.IsDisjointUnion V V' X`: the bordism `X` is `V ⊔ V'`.

## Main results

* `orientation_eq_or_eq_reverse`: a connected manifold has two orientations, `M` and `M̄`.
* `isBoundary_reverse_sum`: the oriented boundary of a bordism from `M` to `N` is `M̄ ⊔ N`.
* `toHom_eq_toHom_iff`, `surjective_toHom`: a morphism is an equivalence class of bordisms.
* `toHom_comp_toHom_eq_iff`: composition is gluing.
* `toHom_eq_ofDiffeo_iff`: the cylinder construction; no orientation has to be compared.
* `toHom_eq_id_iff`, `toHom_eq_braiding_iff`: the identities and the braiding are cylinders.
* `toHom_tensor_toHom_eq_iff`: the tensor product is the disjoint union.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory Filter Function Manifold MonoidalCategory Set Topology

noncomputable section

namespace Checks.UncollaredBordism

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- A connected closed manifold has only the given orientation and the opposite one. -/
theorem orientation_eq_or_eq_reverse [PreconnectedSpace M.carrier]
    (o : Manifold.Orientation (𝓡 m) M.carrier) :
    o = M.orientation ∨ o = M.reverse.orientation :=
  o.eq_or_eq_neg M.orientation

/-- **The boundary of a bordism**, (2.15) of the source: the two ends of a bordism from `M` to `N`
identify the disjoint union of `M`, with the opposite orientation, and `N` with the oriented
boundary. -/
theorem isBoundary_reverse_sum (V : UncollaredBordism M N) :
    (M.reverse.sum N).orientation.IsBoundary (Sum.elim V.inEnd V.outEnd) V.orientation :=
  V.isOrientedCobordism.2

/-- The morphism of the bordism category which a bordism without collars represents: the class of
the collared bordisms which it underlies. -/
def toHom (V : UncollaredBordism M N) : M ⟶ N :=
  Hom.mk V.exists_ofBordism_eq.choose

/-- The morphism of a collared bordism does not depend on the collars. -/
theorem toHom_ofBordism (W : BordismB M N) : (ofBordism W).toHom = Hom.mk W :=
  Hom.mk_eq_mk (ofBordism_equivalent_iff.1 (by
    rw [(ofBordism W).exists_ofBordism_eq.choose_spec]
    exact equivalence_equivalent.refl _))

/-- **Morphisms are equivalence classes of bordisms**: two bordisms represent the same morphism
exactly when an orientation-preserving diffeomorphism commutes with the maps of the ends. -/
theorem toHom_eq_toHom_iff {V V' : UncollaredBordism M N} :
    V.toHom = V'.toHom ↔ V.Equivalent V' := by
  obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
  obtain ⟨W', rfl⟩ := V'.exists_ofBordism_eq
  rw [toHom_ofBordism, toHom_ofBordism, ofBordism_equivalent_iff]
  exact Hom.mk_eq_mk_iff

/-- Every morphism of the bordism category is represented by a bordism. -/
theorem surjective_toHom : Surjective (toHom : UncollaredBordism M N → (M ⟶ N)) := fun f => by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  exact ⟨ofBordism W, toHom_ofBordism W⟩

/-- **Composition is gluing along the common end.** -/
theorem toHom_comp_toHom_eq_iff {V₁ : UncollaredBordism M N} {V₂ : UncollaredBordism N P}
    {X : UncollaredBordism M P} :
    V₁.toHom ≫ V₂.toHom = X.toHom ↔ ∃ j₁ j₂, V₁.IsGluing V₂ X j₁ j₂ := by
  obtain ⟨W₁, rfl⟩ := V₁.exists_ofBordism_eq
  obtain ⟨W₂, rfl⟩ := V₂.exists_ofBordism_eq
  obtain ⟨Y, rfl⟩ := X.exists_ofBordism_eq
  rw [toHom_ofBordism, toHom_ofBordism, toHom_ofBordism, exists_isGluing_iff]
  exact Hom.mk_comp_mk_eq_mk_iff

/-! ### Cylinders -/

/-- A diffeomorphism of bordisms which commutes with the incoming ends preserves orientation if
every component has points of the incoming end. -/
theorem preserves_of_inEnd {W W' : BordismB M N}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x)
    (hW : ∀ w, ∃ x, W.inEnd x ∈ connectedComponent w) :
    W.orientation.Preserves W'.orientation ψ := fun w => by
  obtain ⟨x, hx⟩ := hW w
  obtain ⟨Φ, ε, hε, hΦ, -, hΦo⟩ := exists_diffeomorph_comp_collar_eq (c := ψ ∘ W.inCollar)
    (c' := W'.inCollar) (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    hin
  have hΦW := hΦo W'.orientation _ W'.preserves_inCollar
  set p₀ : EuclideanHalfSpace 1 × M.carrier := (halfLineMk 0, x)
  have hnear : ∀ᶠ p in 𝓝 p₀, halfLineCoord p.1 < ε :=
    (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds (by simpa [p₀, halfLineCoord_mk_of_nonneg le_rfl] using hε))
  have h₁ : W.orientation.PreservesAt W'.orientation (Φ ∘ ψ) (W.inCollar p₀) :=
    Orientation.PreservesAt.of_comp_right (W.preserves_inCollar p₀)
      ((W'.preserves_inCollar p₀).congr_of_eventuallyEq (hnear.mono fun p hp => (hΦ p hp).symm))
      ((ψ.trans Φ).contMDiff.mdifferentiable (by simp) _)
      ((W.isLocalDiffeomorph_inCollar p₀).mdifferentiableAt (by simp))
  have h₂ : W.orientation.PreservesAt W'.orientation ψ (W.inEnd x) :=
    Orientation.PreservesAt.of_comp_left (hΦW _) h₁ (Φ.mdifferentiable (by simp) _)
      (ψ.mdifferentiable (by simp) _)
  exact h₂.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_connectedComponent (fun y _ => ψ.isLocalDiffeomorph y) hx mem_connectedComponent

/-- The bordism `V` from `M` to `N` is the **cylinder of the diffeomorphism** `φ : M ≃ N`, (2.17) of
the source: its manifold is `M × [0, 1]`, the incoming end is `M × {0}`, and the outgoing end is
`M × {1}`, identified with `N` by `φ`. -/
def IsCylinder (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (V : UncollaredBordism M N) : Prop :=
  ∃ Θ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡 m).prod (𝓡∂ 1)⟯ (M.carrier × Icc (0 : ℝ) 1),
    (∀ x, Θ (V.inEnd x) = (x, 0)) ∧ ∀ x, Θ (V.outEnd (φ x)) = (x, 1)

/-- **The cylinder construction**: a bordism represents the isomorphism which the bordism category
attaches to an orientation-preserving diffeomorphism exactly when it is its cylinder. -/
theorem toHom_eq_ofDiffeo_iff {φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (hφ : M.orientation.Preserves N.orientation φ) {V : UncollaredBordism M N} :
    V.toHom = Hom.ofDiffeo φ hφ ↔ V.IsCylinder φ := by
  obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
  let c := (cylinderDiffeomorph M).trans
    (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) M.carrier ∞)
  have hi : ∀ x, c ((BordismB.ofDiffeo φ hφ).inEnd x) = (x, 0) := fun x =>
    congrArg Prod.swap (inEnd_cylinder_apply M x)
  have ho : ∀ x, c ((BordismB.ofDiffeo φ hφ).outEnd (φ x)) = (x, 1) := fun x =>
    (congrArg Prod.swap (outEnd_cylinder_apply M (φ.symm (φ x)))).trans
      (Prod.ext (φ.symm_apply_apply x) rfl)
  rw [toHom_ofBordism, show Hom.ofDiffeo φ hφ = Hom.mk (BordismB.ofDiffeo φ hφ) from rfl,
    Hom.mk_eq_mk_iff]
  constructor
  · intro h
    obtain ⟨ψ, -, h₁, h₂⟩ := equiv_iff_exists_boundary.1 h
    exact ⟨ψ.trans c, fun x => (congrArg c (h₁ x)).trans (hi x),
      fun x => (congrArg c (h₂ (φ x))).trans (ho x)⟩
  · rintro ⟨Θ, h₁, h₂⟩
    have h₁' : ∀ x, (Θ.trans c.symm) (W.inEnd x) = (BordismB.ofDiffeo φ hφ).inEnd x := fun x =>
      c.injective ((c.apply_symm_apply _).trans ((h₁ x).trans (hi x).symm))
    refine equiv_of_boundary (Θ.trans c.symm) (preserves_of_inEnd _ h₁' fun w => ?_) h₁' fun y => ?_
    · have hγ : Continuous fun s : Icc (0 : ℝ) 1 => Θ.symm ((Θ w).1, s) :=
        Θ.symm.continuous.comp (continuous_const.prodMk continuous_id)
      exact ⟨(Θ w).1, (isPreconnected_range hγ).subset_connectedComponent
        ⟨(Θ w).2, Θ.symm_apply_apply w⟩
        ⟨0, Θ.injective ((Θ.apply_symm_apply _).trans (h₁ _).symm)⟩⟩
    · obtain ⟨x, rfl⟩ := φ.surjective y
      exact c.injective ((c.apply_symm_apply _).trans ((h₂ x).trans (ho x).symm))

/-- **The identities are the cylinders** `M × [0, 1]`. -/
theorem toHom_eq_id_iff {V : UncollaredBordism M M} :
    V.toHom = 𝟙 M ↔ V.IsCylinder (Diffeomorph.refl (𝓡 m) M.carrier ∞) :=
  toHom_eq_ofDiffeo_iff (preserves_refl M)

/-! ### Disjoint unions -/

/-- The bordism `X` is the **disjoint union** of the bordisms `V` and `V'`, with its ends. -/
def IsDisjointUnion (V : UncollaredBordism M N) (V' : UncollaredBordism M' N')
    (X : UncollaredBordism (M.sum M') (N.sum N')) : Prop :=
  ∃ Θ : (V.carrier ⊕ V'.carrier) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier,
    (V.orientation.sum V'.orientation).Preserves X.orientation Θ ∧
      (∀ x, Θ (Sum.map V.inEnd V'.inEnd x) = X.inEnd x) ∧
        ∀ y, Θ (Sum.map V.outEnd V'.outEnd y) = X.outEnd y

/-- **The tensor product of morphisms is the disjoint union of bordisms.** -/
theorem toHom_tensor_toHom_eq_iff {V : UncollaredBordism M N} {V' : UncollaredBordism M' N'}
    {X : UncollaredBordism (M.sum M') (N.sum N')} :
    V.toHom ⊗ₘ V'.toHom = X.toHom ↔ V.IsDisjointUnion V' X := by
  obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
  obtain ⟨W', rfl⟩ := V'.exists_ofBordism_eq
  obtain ⟨Y, rfl⟩ := X.exists_ofBordism_eq
  have hi : ∀ x, (W.sum W').inEnd x = Sum.map W.inEnd W'.inEnd x := by rintro (x | x) <;> rfl
  have ho : ∀ y, (W.sum W').outEnd y = Sum.map W.outEnd W'.outEnd y := by rintro (y | y) <;> rfl
  rw [toHom_ofBordism, toHom_ofBordism, toHom_ofBordism]
  refine (Hom.mk_eq_mk_iff (W := W.sum W')).trans (equiv_iff_exists_boundary.trans ?_)
  exact exists_congr fun Θ => and_congr_right' (and_congr
    (forall_congr' fun x => Eq.congr_left (congrArg Θ (hi x)))
    (forall_congr' fun y => Eq.congr_left (congrArg Θ (ho y))))

/-- **The braiding is a cylinder**, (2.18) of the source: that of the canonical diffeomorphism
`M ⊔ N ≃ N ⊔ M`. -/
theorem toHom_eq_braiding_iff {V : UncollaredBordism (M.sum N) (N.sum M)} :
    V.toHom = (β_ M N).hom ↔ V.IsCylinder (ClosedOrientedManifold.sumComm M N) :=
  toHom_eq_ofDiffeo_iff (ClosedOrientedManifold.preserves_sumComm M N)

end Checks.UncollaredBordism
