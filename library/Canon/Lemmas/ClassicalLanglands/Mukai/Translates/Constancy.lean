import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.CechProduct

/-!
# A cocycle of functions on a product is a coboundary fibrewise if it is one on a fibre

Let `A` be separated and quasi-compact and let `Y` have only constant functions. A family of
functions `c i j` on the intersections of an open cover of `A × Y` which has a primitive on every
affine open gives, over each affine open `E` of `Y`, a class in `H¹(A, O) ⊗ Γ(E, O)`; a linear
form on `H¹(A, O)` turns these into a global, hence constant, function on `Y`. So if `c` has a
primitive on one fibre it has one over each affine open of `Y`.

## Main results

* `ClassicalLanglands.exists_isPrimitive_preimage`.
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A Y : Over (Spec (CommRingCat.of k))}
  {ι : Type w} [Small.{u} ι] {W : ι → (A ⊗ Y).left.Opens}
  {c : ∀ i j, Γ((A ⊗ Y).left, W i ⊓ W j)} {κ : Type} {U : κ → A.left.Opens}

theorem productOpen_mono {U' U : A.left.Opens} (hU : U' ≤ U) {E' E : Y.left.Opens} (hE : E' ≤ E) :
    productOpen U' E' ≤ productOpen U E :=
  inf_le_inf ((fst A Y).left.preimage_mono hU) ((snd A Y).left.preimage_mono hE)

omit [Small.{u} ι] in
/-- The differences of primitives over the products with an affine open of the second factor. -/
theorem exists_differences (hW : ⊤ ≤ ⨆ i, W i) [Small.{u} ι] {E : Y.left.Opens}
    {b : ∀ a, ∀ i, Γ((A ⊗ Y).left, productOpen (U a) E ⊓ W i)}
    (hb : ∀ a, IsPrimitive c (productOpen (U a) E) (b a)) (p : κ × κ) :
    ∃ θ : Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E),
      ∀ i, restrictSections (A ⊗ Y) inf_le_left θ =
        restrictSections (A ⊗ Y) (inf_le_inf_right _ (productOpen_mono inf_le_left le_rfl))
            (b p.1 i) -
          restrictSections (A ⊗ Y) (inf_le_inf_right _ (productOpen_mono inf_le_right le_rfl))
            (b p.2 i) :=
  (((hb p.1).mono (productOpen_mono inf_le_left le_rfl)).existsUnique_sub
    (le_top.trans hW) ((hb p.2).mono (productOpen_mono inf_le_right le_rfl))).exists

variable [Finite κ] [A.left.IsSeparated]

/-- A linear form on families on the double intersections which kills coboundaries gives a
function on `E` not depending on the primitives chosen. -/
theorem coefficient_differences_eq (hW : ⊤ ≤ ⨆ i, W i) (hU : ∀ a, IsAffineOpen (U a))
    {E E' : Y.left.Opens} (hE : IsAffineOpen E) (hE' : IsAffineOpen E') (hle : E' ≤ E)
    {l : (∀ p : κ × κ, Γ(A.left, U p.1 ⊓ U p.2)) →ₗ[k] k}
    (hl : ∀ h : ∀ a, Γ(A.left, U a), l (fun p => restrictSections A inf_le_left (h p.1) -
      restrictSections A inf_le_right (h p.2)) = 0)
    {Φ : (∀ p : κ × κ, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E)) →+ Γ(Y.left, E)}
    (hΦ : ∀ r x, Φ (productFunction r x) = r * algebraMap k Γ(Y.left, E) (l x))
    {Φ' : (∀ p : κ × κ, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E')) →+ Γ(Y.left, E')}
    (hΦ' : ∀ r x, Φ' (productFunction r x) = r * algebraMap k Γ(Y.left, E') (l x))
    {b : ∀ a, ∀ i, Γ((A ⊗ Y).left, productOpen (U a) E ⊓ W i)}
    (hb : ∀ a, IsPrimitive c (productOpen (U a) E) (b a))
    {b' : ∀ a, ∀ i, Γ((A ⊗ Y).left, productOpen (U a) E' ⊓ W i)}
    (hb' : ∀ a, IsPrimitive c (productOpen (U a) E') (b' a))
    {θ : ∀ p : κ × κ, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E)}
    (hθ : ∀ p i, restrictSections (A ⊗ Y) inf_le_left (θ p) =
      restrictSections (A ⊗ Y) (inf_le_inf_right (W i) (productOpen_mono inf_le_left le_rfl))
          (b p.1 i) -
        restrictSections (A ⊗ Y) (inf_le_inf_right (W i) (productOpen_mono inf_le_right le_rfl))
          (b p.2 i))
    {θ' : ∀ p : κ × κ, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E')}
    (hθ' : ∀ p i, restrictSections (A ⊗ Y) inf_le_left (θ' p) =
      restrictSections (A ⊗ Y) (inf_le_inf_right (W i) (productOpen_mono inf_le_left le_rfl))
          (b' p.1 i) -
        restrictSections (A ⊗ Y) (inf_le_inf_right (W i) (productOpen_mono inf_le_right le_rfl))
          (b' p.2 i)) :
    restrictSections Y hle (Φ θ) = Φ' θ' := by
  have hU₂ : ∀ p : κ × κ, IsAffineOpen (U p.1 ⊓ U p.2) := fun p => (hU p.1).inf (hU p.2)
  -- restriction commutes with the forms
  let ρ := fun (z : ∀ p : κ × κ, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E)) (p : κ × κ) =>
    restrictSections (A ⊗ Y) (productOpen_mono le_rfl hle) (z p)
  have hρ : ∀ z, restrictSections Y hle (Φ z) = Φ' (ρ z) := by
    refine productFunction_induction hU₂ hE _ (fun z z' hz hz' => ?_) fun r x => ?_
    · rw [show ρ (z + z') = ρ z + ρ z' from funext fun p => map_add _ _ _, map_add, map_add,
        map_add, hz, hz']
    · rw [hΦ, map_mul, AlgHom.commutes, ← hΦ']
      refine congrArg Φ' (funext fun p => ?_)
      change _ = restrictSections (A ⊗ Y) _ (_ * _)
      rw [map_mul, restrictSections_pullSection (snd A Y) _ _ inf_le_right hle,
        restrictSections_pullSection (fst A Y) _ _ inf_le_left le_rfl]
      exact congrArg (_ * pullSection (fst A Y) _ ·)
        (ConcreteCategory.congr_hom (A.left.presheaf.map_id _) _).symm
  -- the differences differ by a coboundary
  choose h hh using fun a => (((hb a).mono (productOpen_mono (le_refl (U a)) hle)).existsUnique_sub
    (le_top.trans hW) (hb' a)).exists
  have hsub : ρ θ - θ' = fun p => restrictSections (A ⊗ Y) (productOpen_mono inf_le_left le_rfl)
      (h p.1) - restrictSections (A ⊗ Y) (productOpen_mono inf_le_right le_rfl) (h p.2) := by
    funext p
    refine (A ⊗ Y).left.sheaf.eq_of_locally_eq'
      (fun i => productOpen (U p.1 ⊓ U p.2) E' ⊓ W i) _ (fun i => homOfLE inf_le_left)
      (fun x hx => ?_) _ _ fun i => ?_
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW (Opens.mem_top x))
      exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
    · change restrictSections (A ⊗ Y) inf_le_left (ρ θ p - θ' p) =
        restrictSections (A ⊗ Y) inf_le_left (_ - _)
      have hθi := congrArg
        (restrictSections (A ⊗ Y) (inf_le_inf_right (W i) (productOpen_mono le_rfl hle))) (hθ p i)
      have h1 := congrArg (restrictSections (A ⊗ Y)
        (inf_le_inf_right (W i) (productOpen_mono inf_le_left le_rfl) :
          productOpen (U p.1 ⊓ U p.2) E' ⊓ W i ≤ productOpen (U p.1) E' ⊓ W i)) (hh p.1 i)
      have h2 := congrArg (restrictSections (A ⊗ Y)
        (inf_le_inf_right (W i) (productOpen_mono inf_le_right le_rfl) :
          productOpen (U p.1 ⊓ U p.2) E' ⊓ W i ≤ productOpen (U p.2) E' ⊓ W i)) (hh p.2 i)
      simp only [map_sub, restrictSections_restrictSections] at hθi h1 h2
      simp only [ρ, map_sub, restrictSections_restrictSections]
      rw [hθi, hθ' p i]
      linear_combination -h1 + h2
  -- which the form kills
  have hδ : ∀ z : ∀ a, Γ((A ⊗ Y).left, productOpen (U a) E'),
      Φ' (fun p => restrictSections (A ⊗ Y) (productOpen_mono inf_le_left le_rfl) (z p.1) -
        restrictSections (A ⊗ Y) (productOpen_mono inf_le_right le_rfl) (z p.2)) = 0 := by
    refine productFunction_induction hU hE' _ (fun z z' hz hz' => ?_) fun r x => ?_
    · rw [show (fun p : κ × κ => restrictSections (A ⊗ Y) (productOpen_mono inf_le_left le_rfl)
          ((z + z') p.1) - restrictSections (A ⊗ Y) (productOpen_mono inf_le_right le_rfl)
          ((z + z') p.2)) = (fun p : κ × κ => restrictSections (A ⊗ Y) (productOpen_mono inf_le_left le_rfl)
          (z p.1) - restrictSections (A ⊗ Y) (productOpen_mono inf_le_right le_rfl) (z p.2)) +
          fun p : κ × κ => restrictSections (A ⊗ Y) (productOpen_mono inf_le_left le_rfl) (z' p.1) -
            restrictSections (A ⊗ Y) (productOpen_mono inf_le_right le_rfl) (z' p.2) from
          funext fun p => by simp only [Pi.add_apply, map_add]; abel, map_add, hz, hz', add_zero]
    · have key : (fun p : κ × κ => restrictSections (A ⊗ Y) (productOpen_mono inf_le_left le_rfl)
          (productFunction r x p.1) -
          restrictSections (A ⊗ Y) (productOpen_mono inf_le_right le_rfl)
            (productFunction r x p.2)) =
          productFunction r (fun p => restrictSections A inf_le_left (x p.1) -
            restrictSections A inf_le_right (x p.2)) := funext fun p => by
        have hr : ∀ {U₁ U₂ : A.left.Opens} (hU' : U₂ ≤ U₁),
            restrictSections (A ⊗ Y) (productOpen_mono hU' (le_refl E'))
              (pullSection (snd A Y) inf_le_right r) = pullSection (snd A Y) inf_le_right r :=
          fun hU' => restrictSections_algebraMap (productOpen_mono hU' le_rfl) r
        simp only [productFunction, map_mul, map_sub, mul_sub]
        rw [hr inf_le_left, hr inf_le_right,
          restrictSections_pullSection (fst A Y) _ _ inf_le_left inf_le_left,
          restrictSections_pullSection (fst A Y) _ _ inf_le_left inf_le_right]
      rw [key, hΦ', hl, map_zero, mul_zero]
  rw [hρ, ← sub_eq_zero, ← map_sub, hsub]
  exact hδ h

/-- **Constancy.** A family of functions on the intersections of a cover of `A × Y`, with
primitives on affine opens and on the fibre at `y₀`, has a primitive over each affine open of
`Y`. -/
theorem exists_isPrimitive_preimage [CompactSpace A.left] (hW : ⊤ ≤ ⨆ i, W i)
    (haff : ∀ O, IsAffineOpen O → ∃ b, IsPrimitive c O b)
    (hY : Function.Bijective (algebraMap k Γ(Y.left, ⊤))) (y₀ : 𝟙_ _ ⟶ Y)
    (hslice : ∃ b₀, IsPrimitive (W := fun i => (lift (𝟙 A) (toUnit A ≫ y₀)).left ⁻¹ᵁ W i)
      (fun i j => pullSection (lift (𝟙 A) (toUnit A ≫ y₀)) le_rfl (c i j)) ⊤ b₀)
    {E : Y.left.Opens} (hE : IsAffineOpen E) :
    ∃ b, IsPrimitive c ((snd A Y).left ⁻¹ᵁ E) b := by
  obtain ⟨n, U, hU, hUtop⟩ := Scheme.exists_finite_affine_cover A.left
  have hU₂ : ∀ p : Fin n × Fin n, IsAffineOpen (U p.1 ⊓ U p.2) := fun p => (hU p.1).inf (hU p.2)
  choose b hb using fun (E : Y.left.affineOpens) a => haff (productOpen (U a) E.1)
    (closure_range_appLE_union_range_appLE (hU a) E.2
      (show IsPullback (fst A Y).left (snd A Y).left A.hom Y.hom from
        IsPullback.of_hasPullback _ _) rfl).1
  choose θ hθ using fun E => exists_differences hW (hb E)
  suffices h0 : ∀ (l : (∀ p : Fin n × Fin n, Γ(A.left, U p.1 ⊓ U p.2)) →ₗ[k] k),
      (∀ h : ∀ a, Γ(A.left, U a), l (fun p => restrictSections A inf_le_left (h p.1) -
        restrictSections A inf_le_right (h p.2)) = 0) →
      ∀ Φ : (∀ p : Fin n × Fin n, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E)) →+ Γ(Y.left, E),
        (∀ r x, Φ (productFunction r x) = r * algebraMap k Γ(Y.left, E) (l x)) →
          Φ (θ ⟨E, hE⟩) = 0 by
    obtain ⟨h, hh⟩ := exists_eq_sub_of_forall_coefficient hU (fun a a' => (hU a).inf (hU a')) hE
      (θ ⟨E, hE⟩) h0
    refine IsPrimitive.exists_glue (O := fun a => productOpen (U a) E) (fun a => inf_le_right)
      (fun x hx => ?_) (fun a => (hb ⟨E, hE⟩ a).add (-h a)) fun a a' i V ha ha' hi => ?_
    · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hUtop.ge (Opens.mem_top ((fst A Y).left x)))
      exact Opens.mem_iSup.2 ⟨a, ha, hx⟩
    · have hV : V ≤ productOpen (U a ⊓ U a') E ⊓ W i :=
        le_inf (le_inf (le_inf (ha.trans inf_le_left) (ha'.trans inf_le_left))
          (ha.trans inf_le_right)) hi
      have h1 := congrArg (restrictSections (A ⊗ Y) hV) (hθ ⟨E, hE⟩ (a, a') i)
      have h2 := congrArg (restrictSections (A ⊗ Y) (hV.trans inf_le_left)) (hh (a, a'))
      simp only [map_sub, restrictSections_restrictSections] at h1 h2
      simp only [map_add, map_neg, restrictSections_restrictSections]
      linear_combination h2 - h1
  intro l hl Φ hΦ
  choose Ψ hΨ using fun E : Y.left.affineOpens => exists_coefficient (Y := Y)
    (V := fun p : Fin n × Fin n => U p.1 ⊓ U p.2) hU₂ E.2 l
  let f (E : Y.left.affineOpens) : Γ(Y.left, E.1) := Ψ E (θ E)
  have hf : ∀ (E E' : Y.left.affineOpens) (h : E'.1 ≤ E.1),
      restrictSections Y h (f E) = f E' := fun E E' h =>
    coefficient_differences_eq hW hU E.2 E'.2 h hl (hΨ E) (hΨ E') (hb E) (hb E') (hθ E) (hθ E')
  obtain ⟨F, hF, -⟩ := Y.left.sheaf.existsUnique_gluing' (fun E : Y.left.affineOpens => E.1) ⊤
    (fun E => homOfLE le_top) (fun y _ => by
      obtain ⟨E, hE, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
      exact Opens.mem_iSup.2 ⟨⟨E, hE⟩, hy⟩) f fun E E' => by
    refine Y.left.sheaf.eq_of_locally_eq'
      (fun D : {D : Y.left.affineOpens // D.1 ≤ E.1 ⊓ E'.1} => D.1.1) _
      (fun D => homOfLE D.2) (fun y hy => ?_) _ _ fun D => ?_
    · obtain ⟨D, hD, hyD, hle⟩ := exists_isAffineOpen_mem_and_subset hy
      exact Opens.mem_iSup.2 ⟨⟨⟨D, hD⟩, hle⟩, hyD⟩
    · change restrictSections Y D.2 (restrictSections Y inf_le_left (f E)) =
        restrictSections Y D.2 (restrictSections Y inf_le_right (f E'))
      rw [restrictSections_restrictSections, restrictSections_restrictSections, hf, hf]
  obtain ⟨r, rfl⟩ := hY.2 F
  -- the constant is zero
  have hr : r = 0 := by
    obtain ⟨z, hz⟩ : ∃ z, z = y₀.left (IsLocalRing.closedPoint k) := ⟨_, rfl⟩
    obtain ⟨E₀, hE₀, hzE, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    have hy : (⊤ : (𝟙_ (Over (Spec (CommRingCat.of k)))).left.Opens) ≤ y₀.left ⁻¹ᵁ E₀ :=
      fun x _ => by
        change y₀.left x ∈ E₀
        rw [Subsingleton.elim (α := PrimeSpectrum k) x (IsLocalRing.closedPoint k), ← hz]
        exact hzE
    have hbij : Function.Bijective
        (algebraMap k Γ((𝟙_ (Over (Spec (CommRingCat.of k)))).left, ⊤)) := by
      change Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (𝟙 (Spec (CommRingCat.of k)) : _ ⟶ _).appLE ⊤ ⊤ le_top)
      rw [show (𝟙 (Spec (CommRingCat.of k)) : Spec (CommRingCat.of k) ⟶ _).appLE ⊤ ⊤ le_top = 𝟙 _ from
        (Scheme.Hom.appLE_eq_app _).trans (Scheme.Hom.id_app _), Category.comp_id]
      exact ConcreteCategory.bijective_of_isIso _
    let ev : Γ(Y.left, E₀) →ₐ[k] k :=
      (AlgEquiv.ofBijective (Algebra.ofId k _) hbij).symm.toAlgHom.comp (pullSectionAlgHom y₀ hy)
    let s := lift (𝟙 A) (toUnit A ≫ y₀)
    have hfst : s ≫ fst A Y = 𝟙 A := lift_fst _ _
    have hsnd : s ≫ snd A Y = toUnit A ≫ y₀ := lift_snd _ _
    have hsle : ∀ V : A.left.Opens, V ≤ s.left ⁻¹ᵁ productOpen V E₀ := fun V => le_inf
      (show V ≤ s.left ⁻¹ᵁ (fst A Y).left ⁻¹ᵁ V by
        rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, hfst]; rfl)
      (show V ≤ s.left ⁻¹ᵁ (snd A Y).left ⁻¹ᵁ E₀ by
        rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, hsnd]
        exact fun x _ => hy (Opens.mem_top ((toUnit A).left x)))
    let σ := fun (z : ∀ p : Fin n × Fin n, Γ((A ⊗ Y).left, productOpen (U p.1 ⊓ U p.2) E₀))
      (p : Fin n × Fin n) => pullSection s (hsle (U p.1 ⊓ U p.2)) (z p)
    have hσ : ∀ z, l (σ z) = ev (Ψ ⟨E₀, hE₀⟩ z) := by
      refine productFunction_induction hU₂ hE₀ _ (fun z z' hz hz' => ?_) fun e x => ?_
      · rw [show σ (z + z') = σ z + σ z' from funext fun p => map_add _ _ _, map_add, map_add,
          map_add, hz, hz']
      · have he : ∀ p, σ (productFunction e x) p = ev e • x p := fun p => by
          change pullSection s _ (_ * _) = _
          rw [map_mul, Algebra.smul_def]
          refine congrArg₂ (· * ·) ?_ ?_
          · obtain ⟨d, hd⟩ := hbij.2 (pullSection y₀ hy e)
            have hev : ev e = d := by
              change (AlgEquiv.ofBijective (Algebra.ofId k _) hbij).symm (pullSection y₀ hy e) = d
              rw [← hd]
              exact AlgEquiv.symm_apply_apply (AlgEquiv.ofBijective (Algebra.ofId k _) hbij) d
            rw [hev]
            refine Eq.trans ?_ (pullSection_algebraMap (toUnit A) (U := ⊤)
              (V := U p.1 ⊓ U p.2) le_top d)
            rw [hd]
            rw [pullSection_pullSection s (snd A Y) _ _ (U := E₀),
              pullSection_pullSection (toUnit A) y₀ _ _ (U := E₀)]
            simp only [hsnd]
          · change ((fst A Y).left.appLE _ _ _ ≫ s.left.appLE _ _ _) (x p) = x p
            rw [Scheme.Hom.appLE_comp_appLE]
            simp only [← Over.comp_left, hfst]
            simp only [Scheme.Hom.appLE]
            exact ConcreteCategory.congr_hom (A.left.presheaf.map_id _) _
        rw [show σ (productFunction e x) = ev e • x from funext he, map_smul, hΨ, map_mul,
          AlgHom.commutes]
        rfl
    obtain ⟨b₀, hb₀⟩ := hslice
    -- on the fibre the differences are a coboundary
    choose h hh using fun a => (((hb ⟨E₀, hE₀⟩ a).pullback s (hsle (U a))).existsUnique_sub
      (show U a ≤ ⨆ i, s.left ⁻¹ᵁ W i from fun x _ =>
        let ⟨i, hi⟩ := Opens.mem_iSup.1 (hW (Opens.mem_top (s.left x)))
        Opens.mem_iSup.2 ⟨i, hi⟩)
      (hb₀.mono le_top)).exists
    have hθσ : σ (θ ⟨E₀, hE₀⟩) = fun p => restrictSections A inf_le_left (h p.1) -
        restrictSections A inf_le_right (h p.2) := funext fun p => by
      refine A.left.sheaf.eq_of_locally_eq' (fun i => U p.1 ⊓ U p.2 ⊓ s.left ⁻¹ᵁ W i) _
        (fun i => homOfLE inf_le_left) (fun x hx => ?_) _ _ fun i => ?_
      · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW (Opens.mem_top (s.left x)))
        exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
      · change restrictSections A inf_le_left (σ _ p) = restrictSections A inf_le_left (_ - _)
        let b₁ := fun a => pullSection s (inf_le_inf_right (s.left ⁻¹ᵁ W i) (hsle (U a)))
          (b ⟨E₀, hE₀⟩ a i)
        let b₀' : Γ(A.left, U p.1 ⊓ U p.2 ⊓ s.left ⁻¹ᵁ W i) :=
          restrictSections A (inf_le_inf_right _ le_top) (b₀ i)
        have h1 : ∀ a (ha : U p.1 ⊓ U p.2 ≤ U a),
            restrictSections A (inf_le_left.trans ha) (h a) =
              restrictSections A (inf_le_inf_right (s.left ⁻¹ᵁ W i) ha) (b₁ a) - b₀' := fun a ha => by
          refine ((restrictSections_restrictSections inf_le_left
            (inf_le_inf_right (s.left ⁻¹ᵁ W i) ha) (h a)).symm.trans
              (congrArg _ (hh a i))).trans ?_
          refine (map_sub _ _ _).trans (congrArg (restrictSections A _ (b₁ a) - ·) ?_)
          exact restrictSections_restrictSections _ _ _
        rw [map_sub, restrictSections_restrictSections, restrictSections_restrictSections,
          h1 p.1 inf_le_left, h1 p.2 inf_le_right,
          restrictSections_pullSection s _ _ (inf_le_inf_right _ (hsle (U p.1 ⊓ U p.2))) inf_le_left]
        refine ((congrArg _ (hθ ⟨E₀, hE₀⟩ p i)).trans (map_sub _ _ _)).trans ?_
        have h2 : ∀ a (ha : U p.1 ⊓ U p.2 ≤ U a),
            pullSection s (inf_le_inf_right (s.left ⁻¹ᵁ W i) (hsle (U p.1 ⊓ U p.2)))
              (restrictSections (A ⊗ Y) (inf_le_inf_right (W i) (productOpen_mono ha le_rfl))
                (b ⟨E₀, hE₀⟩ a i)) =
              restrictSections A (inf_le_inf_right (s.left ⁻¹ᵁ W i) ha) (b₁ a) := fun a ha =>
          (restrictSections_pullSection s _ _ _ _ _).symm
        rw [h2 p.1 inf_le_left, h2 p.2 inf_le_right]
        ring
    have h0 : ev (f ⟨E₀, hE₀⟩) = 0 := (hσ _).symm.trans ((congrArg l hθσ).trans (hl h))
    rw [← hF ⟨E₀, hE₀⟩] at h0
    exact (ev.commutes r).symm.trans ((congrArg ev
      (AlgHom.commutes (restrictSections Y (le_top : E₀ ≤ ⊤)) r)).symm.trans h0)
  have hfE : f ⟨E, hE⟩ = 0 := by
    rw [← hF ⟨E, hE⟩, hr, map_zero]
    exact map_zero (restrictSections Y _)
  have key := coefficient_differences_eq hW hU hE hE le_rfl hl hΦ (hΨ ⟨E, hE⟩) (hb ⟨E, hE⟩)
    (hb ⟨E, hE⟩) (hθ ⟨E, hE⟩) (hθ ⟨E, hE⟩)
  rw [show Ψ ⟨E, hE⟩ (θ ⟨E, hE⟩) = f ⟨E, hE⟩ from rfl, hfE] at key
  exact (ConcreteCategory.congr_hom (Y.left.presheaf.map_id (op E)) _).symm.trans key

end ClassicalLanglands

end
