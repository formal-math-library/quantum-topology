/-
The automorphism groups of the points of a presented stack.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.FixedVector
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.AutFunctor
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.Diagonal
import Canon.ClassicalLanglands.StackPoints

/-!
# Automorphism groups of points of a presented stack

The automorphisms of the pullbacks of a `k`-point are represented by the Hopf algebra of the
automorphism functor of the point's double coset, so their group is unipotent when that is. In
characteristic zero it is enough that the `k`-points of the group are unipotent, by Kolchin's
theorem.

## Main results

* `BunUnipotent.exists_ker_mapAut_comp_eq`: automorphisms pull back along maps of objects.
* `BunUnipotent.hasUnipotentAutomorphismGroup_of_isUnipotentPoint`: a group of unipotent points that
  represents the automorphisms.
* `BunUnipotent.Cospan.Presentation.hasUnipotentAutomorphismGroup`: the criterion.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids
open scoped MonObj

namespace BunUnipotent

section

variable {k : Type u} [Field k] {𝒳 : Type w} [Category.{u} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} [p.IsFiberedInGroupoids]

/-- An automorphism over the identity of the base is pulled back along every map of objects. -/
theorem exists_ker_mapAut_comp_eq {a b : 𝒳} (f : a ⟶ b) (τ : (p.mapAut b).ker) :
    ∃ σ : (p.mapAut a).ker, σ.1.hom ≫ f = f ≫ τ.1.hom := by
  have hτ : p.map τ.1.hom = 𝟙 _ := congrArg Iso.hom τ.2
  obtain ⟨s, ⟨hs, hsf⟩, -⟩ := existsUnique_lift (p := p) f (f ≫ τ.1.hom) (𝟙 _) (by simp [hτ])
  have : IsIso (p.map s) := hs ▸ inferInstance
  have := isIso_of_isIso_map (p := p) s
  exact ⟨⟨asIso s, MonoidHom.mem_ker.2 (Iso.ext hs)⟩, hsf⟩

/-- In characteristic zero the automorphism group of a rational point is unipotent when the
automorphisms of its pullbacks are the points of an affine algebraic group all of whose `k`-points
are unipotent. -/
theorem hasUnipotentAutomorphismGroup_of_isUnipotentPoint [IsAlgClosed k] [CharZero k] {x : 𝒳}
    (hx : IsIso (p.obj x).hom) {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hA : ∀ h : A →ₐ[k] k, HopfAlgebra.IsUnipotentPoint k h)
    (e : ∀ a : Over x, (p.mapAut a.left).ker ≃*
      (p.obj a.left ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))))
    (he : ∀ (a b : Over x) (f : a ⟶ b) (σ : (p.mapAut a.left).ker) (τ : (p.mapAut b.left).ker),
      σ.1.hom ≫ f.left = f.left ≫ τ.1.hom → e a σ = p.map f.left ≫ e b τ) :
    p.HasUnipotentAutomorphismGroup x := by
  refine ⟨inferInstance, hx, .of k A, ‹_›, fun V _ ↦ exists_coact_eq_tmul_one hA V,
    fun a ↦ (e a).symm, fun a b f g ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := (e b).surjective g
  obtain ⟨σ, hσ⟩ := exists_ker_mapAut_comp_eq f.left τ
  have h : (e a).symm (p.map f.left ≫ e b τ) = σ := (e a).symm_apply_eq.2 (he a b f σ τ hσ).symm
  exact (congrArg (fun σ ↦ σ.1.hom ≫ f.left) h).trans
    (hσ.trans (congrArg (fun τ ↦ f.left ≫ τ.1.hom) ((e b).symm_apply_apply τ).symm))

end

namespace Cospan.Presentation

variable {k : Type u} [Field k] {d : Cospan k} {𝒳 : Type w} [Category.{u} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} (π : Presentation p d)

/-- A scheme over `k` has one map to the spectrum of `k`. -/
theorem affineBase_self_hom_ext {T : Over (Spec (CommRingCat.of k))}
    (v w : T ⟶ affineBase (CommAlgCat.of k k)) : v = w := by
  refine Over.OverMorphism.ext ?_
  have h (u : T ⟶ affineBase (CommAlgCat.of k k)) : u.left = T.hom := by
    have := Over.w u
    rw [show (affineBase (CommAlgCat.of k k)).hom = 𝟙 _ from Spec.map_id _] at this
    exact this
  rw [h v, h w]

/-- An object over an object with invertible structure map is a point. -/
theorem exists_point_of_isIso [p.IsFiberedInGroupoids] (x : 𝒳) [IsIso (p.obj x).hom] :
    ∃ (g : d.M.obj (CommAlgCat.of k k)) (θ : π.obj _ g ⟶ x), IsIso θ := by
  have h : (affineBase (CommAlgCat.of k k)).hom = 𝟙 _ := Spec.map_id _
  obtain ⟨g, θ, -, hθ⟩ := π.exists_point (x := x)
    (A := CommAlgCat.of k k) (Over.isoMk (asIso (p.obj x).hom).symm (by
      rw [h]; exact @IsIso.inv_hom_id _ _ _ _ (p.obj x).hom _))
  exact ⟨g, θ, hθ⟩

section

variable {g : d.M.obj (CommAlgCat.of k k)}

/-- Maps of bases to the point agree. -/
theorem map_eq_map {c : 𝒳} {T : Over (Spec (CommRingCat.of k))} (v : T ⟶ p.obj c)
    (κ : c ⟶ π.obj _ g) (ν : T ⟶ p.obj (π.obj _ g)) : v ≫ p.map κ = ν :=
  (cancel_mono (eqToHom (π.obj_base _ g))).mp (affineBase_self_hom_ext _ _)

variable (g)

/-- The base change of the point to an algebra. -/
abbrev pointChange (A : CommAlgCat.{u} k) : 𝒳 := π.obj A (d.baseChange g A)

variable {g}

/-- An automorphism over the identity of the base of a point's pullback gives an automorphism of
the point's base change. -/
theorem exists_value {A : CommAlgCat.{u} k} {g'' : d.M.obj A} (κ : π.obj A g'' ⟶ π.obj _ g)
    (f : π.obj A g'' ⟶ π.obj A g'') (hf : p.map f = 𝟙 _) :
    ∃ (q₁ q : d.L.obj A × d.R.obj A) (h₁ : d.Carries g'' (d.baseChange g A) q₁)
      (hq : d.Carries g'' g'' q),
      π.arrow (CommAlgCat.ofHom (Algebra.ofId k A)) q₁ h₁ = κ ∧
      π.arrow (𝟙 A) q (by rw [map_id_apply]; exact hq) = f := by
  obtain ⟨i, q₁, h₁, e₁⟩ := π.exists_arrow_eq κ
  obtain rfl : i = CommAlgCat.ofHom (Algebra.ofId k A) :=
    CommAlgCat.hom_ext (Algebra.ext_id _ _ _)
  obtain ⟨q, hq, e⟩ := π.exists_arrow (𝟙 A) f (by simp [hf, affineMap])
  exact ⟨q₁, q, h₁, by simpa [map_id_apply] using hq, e₁, e⟩

end

variable [IsAlgClosed k] [CharZero k]

/-- **Unipotent automorphism groups**: if the automorphism functors of double cosets over `k` have
unipotent Hopf algebras, the `k`-points of the presented stack have unipotent automorphism
groups. -/
theorem hasUnipotentAutomorphismGroup
    [p.IsStackInGroupoids (Scheme.etaleTopology.over (Spec (CommRingCat.of k)))]
    (π : Presentation p d) (hd : d.HasIsoms)
    (hU : ∀ (g : d.M.obj (CommAlgCat.of k k)) {A : Type u} [CommRing A] [Algebra k A]
      (U : CommAlgCat.UniversalPoint (d.autFunctor g) A) (h : A →ₐ[k] k),
      letI := U.hopfAlgebra; HopfAlgebra.IsUnipotentPoint k h)
    (x : 𝒳) (hx : IsIso (p.obj x).hom) : p.HasUnipotentAutomorphismGroup x := by
  have := Functor.IsStackInGroupoids.toIsFiberedInGroupoids (p := p)
    (J := Scheme.etaleTopology.over (Spec (CommRingCat.of k)))
  obtain ⟨g, θ₀, _⟩ := π.exists_point_of_isIso x
  obtain ⟨A, iA, iA', hAfin, ⟨U⟩⟩ := hd.exists_universalPoint g
  let A' : CommAlgCat.{u} k := CommAlgCat.of k A
  let x₀ := π.obj _ g
  let c₁ := π.pointChange g A'
  have hc₁ : d.Carries (d.baseChange g A') (d.M.map (CommAlgCat.ofHom (Algebra.ofId k A')) g) 1 :=
    carries_one _
  have hP₁ : d.Carries (d.baseChange g A') (d.M.map (CommAlgCat.ofHom (Algebra.ofId k A')) g)
      U.point.1 := U.point.2
  let φ : c₁ ⟶ x₀ := π.arrow (CommAlgCat.ofHom (Algebra.ofId k A')) 1 hc₁
  let ψ : c₁ ⟶ x₀ := π.arrow (CommAlgCat.ofHom (Algebra.ofId k A')) U.point.1 hP₁
  -- `(φ, ψ)` factors the pairs of maps to the point from objects over affine schemes
  have haff : ∀ (c' : 𝒳) (φ' ψ' : c' ⟶ x₀), IsAffine (p.obj c').left →
      ∃! χ : c' ⟶ c₁, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
    intro c' φ' ψ' hc'
    obtain ⟨C, g'', θ, hθ⟩ := π.exists_point_of_isAffine c'
    obtain ⟨i, q₁, h₁, e₁⟩ := π.exists_arrow_eq (θ ≫ φ')
    obtain ⟨i₂, q₂, h₂, e₂⟩ := π.exists_arrow_eq (θ ≫ ψ')
    obtain rfl : i = CommAlgCat.ofHom (Algebra.ofId k C) :=
      CommAlgCat.hom_ext (Algebra.ext_id _ _ _)
    obtain rfl : i₂ = CommAlgCat.ofHom (Algebra.ofId k C) :=
      CommAlgCat.hom_ext (Algebra.ext_id _ _ _)
    obtain ⟨t, ht⟩ := (U.bijective C).2 ⟨q₂ * q₁⁻¹, h₁.mul_inv h₂⟩
    have htp : d.mapArrow t U.point.1 = q₂ * q₁⁻¹ := congrArg Subtype.val ht
    have hq₁ : d.Carries g'' (d.M.map t (d.baseChange g A')) q₁ := by
      rw [map_baseChange]; exact h₁
    refine ⟨CategoryTheory.inv θ ≫ π.arrow t q₁ hq₁, ⟨?_, ?_⟩, fun χ ⟨hχ₁, hχ₂⟩ ↦ ?_⟩
    · rw [Category.assoc, IsIso.inv_comp_eq, ← e₁]
      dsimp only [φ]
      rw [π.arrow_comp _ t 1 q₁ hc₁ hq₁ (hc₁.mul_mapArrow hq₁)]
      exact π.arrow_congr _ _ (CommAlgCat.hom_ext (Algebra.ext_id _ _ _)) (by simp [mapArrow])
    · rw [Category.assoc, IsIso.inv_comp_eq, ← e₂]
      dsimp only [ψ]
      rw [π.arrow_comp _ t U.point.1 q₁ hP₁ hq₁ (hP₁.mul_mapArrow hq₁)]
      exact π.arrow_congr _ _ (CommAlgCat.hom_ext (Algebra.ext_id _ _ _))
        (by rw [htp, inv_mul_cancel_right])
    rw [IsIso.eq_inv_comp]
    obtain ⟨t', q', hq', e'⟩ := π.exists_arrow_eq (θ ≫ χ)
    have hφ : π.arrow t' q' hq' ≫ φ =
        π.arrow (CommAlgCat.ofHom (Algebra.ofId k C)) q₁ h₁ := by
      rw [e', Category.assoc, hχ₁, e₁]
    have hψ : π.arrow t' q' hq' ≫ ψ =
        π.arrow (CommAlgCat.ofHom (Algebra.ofId k C)) q₂ h₂ := by
      rw [e', Category.assoc, hχ₂, e₂]
    dsimp only [φ] at hφ
    dsimp only [ψ] at hψ
    rw [π.arrow_comp _ t' 1 q' hc₁ hq' (hc₁.mul_mapArrow hq')] at hφ
    rw [π.arrow_comp _ t' U.point.1 q' hP₁ hq' (hP₁.mul_mapArrow hq')] at hψ
    obtain ⟨-, hq₁'⟩ := π.arrow_inj hφ
    obtain ⟨-, hq₂'⟩ := π.arrow_inj hψ
    obtain rfl : q' = q₁ := by simpa [mapArrow, Prod.mk_one_one] using hq₁'
    have htt : t' = t := (U.bijective C).1 (by
      refine Eq.trans (Subtype.ext ?_) ht.symm
      exact eq_mul_inv_of_mul_eq hq₂')
    rw [← e']
    exact π.arrow_congr _ _ htt rfl
  -- hence all pairs
  have hall : ∀ (c' : 𝒳) (φ' ψ' : c' ⟶ x₀), ∃! χ : c' ⟶ c₁, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
    obtain ⟨c, φc, ψc, -, hP, hu⟩ := π.hasSchematicDiagonal hd x₀ x₀ rfl
    replace hu (c' : 𝒳) (φ' ψ' : c' ⟶ x₀) :=
      hu c' φ' ψ' ((cancel_mono (eqToHom (π.obj_base _ g))).mp (affineBase_self_hom_ext _ _))
    have hc : IsAffine (p.obj c).left := by
      have : IsAffine (p.obj x₀).left := π.isAffine_obj g
      exact isAffine_of_isAffineHom (p.map φc).left
    obtain ⟨s, ⟨hs₁, hs₂⟩, -⟩ := hu c₁ φ ψ
    obtain ⟨r, ⟨hr₁, hr₂⟩, -⟩ := haff c φc ψc hc
    have hrs : r ≫ s = 𝟙 c := (hu c φc ψc).unique
      ⟨by rw [Category.assoc, hs₁, hr₁], by rw [Category.assoc, hs₂, hr₂]⟩
      ⟨Category.id_comp _, Category.id_comp _⟩
    have hsr : s ≫ r = 𝟙 c₁ := (haff c₁ φ ψ (π.isAffine_obj _)).unique
      ⟨by rw [Category.assoc, hr₁, hs₁], by rw [Category.assoc, hr₂, hs₂]⟩
      ⟨Category.id_comp _, Category.id_comp _⟩
    intro c' φ' ψ'
    obtain ⟨χ, ⟨h₁, h₂⟩, huniq⟩ := hu c' φ' ψ'
    refine ⟨χ ≫ r, ⟨by rw [Category.assoc, hr₁, h₁], by rw [Category.assoc, hr₂, h₂]⟩,
      fun χ' ⟨h₁', h₂'⟩ ↦ ?_⟩
    rw [← huniq (χ' ≫ s) ⟨by rw [Category.assoc, hs₁, h₁'], by rw [Category.assoc, hs₂, h₂']⟩,
      Category.assoc, hsr, Category.comp_id]
  let iH : HopfAlgebra k A := U.hopfAlgebra
  -- the map of an automorphism to the group
  let κ (a : Over x) : a.left ⟶ x₀ := a.hom ≫ CategoryTheory.inv θ₀
  have hκ {a b : Over x} (f : a ⟶ b) : f.left ≫ κ b = κ a := by
    simp only [κ, ← Category.assoc, Over.w f]
  let χ (a : Over x) (σ : (p.mapAut a.left).ker) : a.left ⟶ c₁ :=
    (hall a.left (κ a) (σ.1.hom ≫ κ a)).exists.choose
  have hχ₁ (a : Over x) (σ : (p.mapAut a.left).ker) : χ a σ ≫ φ = κ a :=
    (hall a.left (κ a) (σ.1.hom ≫ κ a)).exists.choose_spec.1
  have hχ₂ (a : Over x) (σ : (p.mapAut a.left).ker) : χ a σ ≫ ψ = σ.1.hom ≫ κ a :=
    (hall a.left (κ a) (σ.1.hom ≫ κ a)).exists.choose_spec.2
  let e₀ (a : Over x) (σ : (p.mapAut a.left).ker) :
      p.obj a.left ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) :=
    p.map (χ a σ) ≫ eqToHom (π.obj_base A' _)
  have hid {a : Over x} (σ : (p.mapAut a.left).ker) : p.map σ.1.hom = 𝟙 _ :=
    congrArg Iso.hom σ.2
  -- it is natural
  have hnat (a b : Over x) (f : a ⟶ b) (σ : (p.mapAut a.left).ker) (τ : (p.mapAut b.left).ker)
      (h : σ.1.hom ≫ f.left = f.left ≫ τ.1.hom) : e₀ a σ = p.map f.left ≫ e₀ b τ := by
    have : f.left ≫ χ b τ = χ a σ :=
      (hall a.left (κ a) (σ.1.hom ≫ κ a)).unique
        ⟨by rw [Category.assoc, hχ₁, hκ],
         by rw [Category.assoc, hχ₂, ← Category.assoc, ← h, Category.assoc, hκ]⟩
        ⟨hχ₁ a σ, hχ₂ a σ⟩
    simp only [e₀, ← this, Functor.map_comp, Category.assoc]
  -- it is bijective
  have hbij (a : Over x) : Function.Bijective (e₀ a) := by
    refine ⟨fun σ τ e ↦ ?_, fun v ↦ ?_⟩
    · have hv : p.map (χ a σ) = p.map (χ a τ) :=
        (cancel_mono (eqToHom (π.obj_base A' _))).mp e
      have hχ : χ a σ = χ a τ := hom_ext φ hv (by rw [hχ₁, hχ₁])
      refine Subtype.ext (Iso.ext (hom_ext (κ a) (by rw [hid, hid]) ?_))
      rw [← hχ₂, ← hχ₂, hχ]
    · obtain ⟨ξ, ⟨hξ, hξφ⟩, -⟩ := existsUnique_lift φ (κ a)
        (v ≫ eqToHom (π.obj_base A' (d.baseChange g A')).symm) (π.map_eq_map _ _ _)
      obtain ⟨s, ⟨hs, hsκ⟩, -⟩ := existsUnique_lift (κ a) (ξ ≫ ψ) (𝟙 _) (π.map_eq_map _ _ _)
      have : IsIso (p.map s) := hs ▸ inferInstance
      have := isIso_of_isIso_map (p := p) s
      let σ : (p.mapAut a.left).ker := ⟨asIso s, MonoidHom.mem_ker.2 (Iso.ext hs)⟩
      have : χ a σ = ξ := (hall a.left (κ a) (σ.1.hom ≫ κ a)).unique ⟨hχ₁ a σ, hχ₂ a σ⟩
        ⟨hξφ, hsκ.symm⟩
      refine ⟨σ, ?_⟩
      simp only [this, hξ, Category.assoc, e₀]
      exact (congrArg (v ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id v)
  -- the value on the pullback to an affine scheme
  have hvalue (C : CommAlgCat.{u} k) (g'' : d.M.obj C) (a : π.obj C g'' ⟶ x)
      (σ : (p.mapAut (Over.mk a).left).ker) (q₁ q : d.L.obj C × d.R.obj C)
      (h₁ : d.Carries g'' (d.baseChange g C) q₁) (hq : d.Carries g'' g'' q)
      (ha : π.arrow (CommAlgCat.ofHom (Algebra.ofId k C)) q₁ h₁ = κ (Over.mk a))
      (hσ : π.arrow (𝟙 C) q (by rw [map_id_apply]; exact hq) = σ.1.hom) :
      ∃ t : A' ⟶ C, d.mapArrow t U.point.1 = q₁ * q * q₁⁻¹ ∧
        e₀ (Over.mk a) σ = eqToHom (π.obj_base C g'') ≫ affineMap t := by
    obtain ⟨t, q', hq', e'⟩ := π.exists_arrow_eq (χ (Over.mk a) σ)
    have hφ : π.arrow t q' hq' ≫ φ =
        π.arrow (CommAlgCat.ofHom (Algebra.ofId k C)) q₁ h₁ := by rw [e', hχ₁, ha]
    dsimp only [φ] at hφ
    rw [π.arrow_comp _ t 1 q' hc₁ hq' (hc₁.mul_mapArrow hq')] at hφ
    obtain ⟨-, hq₁'⟩ := π.arrow_inj hφ
    obtain rfl : q' = q₁ := by simpa [mapArrow, Prod.mk_one_one] using hq₁'
    have hψ := (congrArg (· ≫ ψ) e').trans ((hχ₂ _ σ).trans
      (congrArg₂ (· ≫ ·) hσ.symm ha.symm))
    dsimp only [ψ] at hψ
    have hq0 : d.Carries g'' (d.M.map (𝟙 C) g'') q := by rw [map_id_apply]; exact hq
    rw [π.arrow_comp _ t U.point.1 q' hP₁ hq' (hP₁.mul_mapArrow hq'),
      π.arrow_comp _ (𝟙 C) q' q h₁ hq0 (Carries.mul_mapArrow h₁ hq0)] at hψ
    obtain ⟨-, hq₂'⟩ := π.arrow_inj hψ
    refine ⟨t, ?_, ?_⟩
    · rw [eq_mul_inv_iff_mul_eq, hq₂']
      simp [mapArrow]
    · simp only [Over.mk_left, ← e', π.map_arrow, Category.assoc, e₀]
      exact congrArg (eqToHom (π.obj_base C g'') ≫ ·)
        ((congrArg (affineMap t ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))
  -- it is multiplicative on affine test objects
  have hmulC (C : CommAlgCat.{u} k) (g'' : d.M.obj C) (a : π.obj C g'' ⟶ x)
      (σ τ : (p.mapAut (Over.mk a).left).ker) :
      e₀ (Over.mk a) (σ * τ) = e₀ (Over.mk a) σ * e₀ (Over.mk a) τ := by
    obtain ⟨q₁, qσ, h₁, hqσ, ha, hσ⟩ := π.exists_value (κ (Over.mk a)) σ.1.hom (hid σ)
    obtain ⟨q₁', qτ, h₁', hqτ, ha', hτ⟩ := π.exists_value (κ (Over.mk a)) τ.1.hom (hid τ)
    obtain ⟨-, rfl⟩ := π.arrow_inj (ha'.trans ha.symm)
    have hqσ' : d.Carries g'' (d.M.map (𝟙 C) g'') qσ := by rw [map_id_apply]; exact hqσ
    have hqτ' : d.Carries g'' (d.M.map (𝟙 C) g'') qτ := by rw [map_id_apply]; exact hqτ
    have hq : d.Carries g'' g'' (qσ * qτ) := by
      have := Carries.mul_mapArrow hqσ' hqτ'
      simpa [mapArrow, map_id_apply] using this
    have hστ : π.arrow (𝟙 C) (qσ * qτ) (by rw [map_id_apply]; exact hq) = (σ * τ).1.hom := by
      change _ = τ.1.hom ≫ σ.1.hom
      rw [← hσ, ← hτ, π.arrow_comp (𝟙 C) (𝟙 C) qσ qτ hqσ' hqτ'
        (Carries.mul_mapArrow hqσ' hqτ')]
      exact π.arrow_congr _ _ (Category.comp_id _).symm (by simp [mapArrow])
    obtain ⟨tσ, htσ, eσ⟩ := hvalue C g'' a σ q₁' qσ h₁' hqσ ha' hσ
    obtain ⟨tτ, htτ, eτ⟩ := hvalue C g'' a τ q₁' qτ h₁' hqτ ha' hτ
    obtain ⟨t, ht, et⟩ := hvalue C g'' a (σ * τ) q₁' (qσ * qτ) h₁' hq ha' hστ
    have key : WithConv.toConv t.hom = WithConv.toConv tσ.hom * WithConv.toConv tτ.hom := by
      refine U.pointsEquiv.injective ?_
      rw [map_mul]
      refine Subtype.ext ?_
      change d.mapArrow t U.point.1 =
        d.mapArrow tσ U.point.1 * d.mapArrow tτ U.point.1
      rw [ht, htσ, htτ]
      group
    rw [et, eσ, eτ]
    refine Eq.trans ?_ (MonObj.comp_mul
      (M := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))
      (eqToHom (π.obj_base C g'')) (affineMap tσ) (affineMap tτ))
    refine congrArg (eqToHom (π.obj_base C g'') ≫ ·) ?_
    exact (congrArg (Spec.mapMulEquiv (R := k) (S := A) (T := C)) key).trans (map_mul _ _ _)
  -- hence on all of them
  have hmul (a : Over x) (σ τ : (p.mapAut a.left).ker) : e₀ a (σ * τ) = e₀ a σ * e₀ a τ := by
    refine Over.OverMorphism.ext (Scheme.Cover.hom_ext (p.obj a.left).left.affineCover _ _
      fun i ↦ ?_)
    let Y : Over (p.obj a.left).left := Over.mk ((p.obj a.left).left.affineCover.f i)
    let b := restrict p a.left (Functor.StackCriterion.testMap (p.obj a.left) Y)
    have : IsAffine (p.obj b).left := by
      have : IsAffine (Functor.StackCriterion.testBase (p.obj a.left) Y).left :=
        inferInstanceAs (IsAffine ((p.obj a.left).left.affineCover.X i))
      exact .of_isIso (eqToHom (restrict_obj p a.left
        (Functor.StackCriterion.testMap (p.obj a.left) Y))).left
    obtain ⟨C, g'', θ, _⟩ := π.exists_point_of_isAffine b
    let f₀ : π.obj C g'' ⟶ a.left := θ ≫ restrictMap p a.left _
    let f : Over.mk (f₀ ≫ a.hom) ⟶ a := Over.homMk f₀
    obtain ⟨σ', hσ'⟩ := exists_ker_mapAut_comp_eq f.left σ
    obtain ⟨τ', hτ'⟩ := exists_ker_mapAut_comp_eq f.left τ
    have hστ' : (σ' * τ').1.hom ≫ f.left = f.left ≫ (σ * τ).1.hom := by
      exact (Category.assoc τ'.1.hom σ'.1.hom f.left).trans
        ((congrArg (τ'.1.hom ≫ ·) hσ').trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ σ.1.hom) hτ').trans (Category.assoc _ _ _))))
    have h := hnat _ _ f _ _ hστ'
    rw [hmulC, hnat _ _ f _ _ hσ', hnat _ _ f _ _ hτ', ← MonObj.comp_mul] at h
    have h' := congrArg (fun v ↦ v.left) h.symm
    simp only [f, f₀, Over.homMk_left, Functor.map_comp, Category.assoc, map_restrictMap,
      Over.comp_left] at h'
    have : IsIso (p.map θ).left := inferInstanceAs (IsIso ((p ⋙ Over.forget _).map θ))
    rw [cancel_epi, cancel_epi] at h'
    exact h'
  exact hasUnipotentAutomorphismGroup_of_isUnipotentPoint hx (hU g U)
    (fun a ↦ MulEquiv.ofBijective (MonoidHom.mk' (e₀ a) (hmul a)) (hbij a)) hnat

end Cospan.Presentation

end BunUnipotent
