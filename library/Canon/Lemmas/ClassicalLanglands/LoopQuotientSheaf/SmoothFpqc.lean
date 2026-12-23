import Canon.Lemmas.ClassicalLanglands.AffineFpqc
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.QuotientIso
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.LoopDescent
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.SmoothCocycle

/-!
# The quotient `LG/L⁺G` of a smooth group is an fpqc sheaf

Let `G` be a smooth affine group over a ring.  A point of `LG/L⁺G` over a faithfully flat algebra
that descends is locally the class of a loop `g`, and the arcs `g₁⁻¹ g₂` on the double overlap form
a one-cocycle.  As that is a coboundary over an fppf algebra, `g` can be changed there into a loop
that descends.  So the fppf quotient `LG/L⁺G` is also the quotient for the fpqc topology.

## Main results

* `AlgebraicGeometry.isSheaf_affineFpqcTopology_of_flat_family`: fpqc sheaves are the functors whose
  points glue along finite flat covering families.
* `AlgebraicGeometry.isSheaf_affineFpqcTopology_loopQuotientSheaf`: the quotient is an fpqc sheaf.
-/

noncomputable section

universe u w

open CategoryTheory Opposite HopfAlgebra TensorProduct Algebra.TensorProduct

/-- An element of the tensor square of a finite product is determined by its components. -/
theorem Algebra.TensorProduct.eq_zero_of_forall_map_eval_eq_zero {R ι : Type*} [CommRing R]
    [Finite ι] {Z : ι → Type*} [∀ i, CommRing (Z i)] [∀ i, Algebra R (Z i)]
    {r : (∀ i, Z i) ⊗[R] (∀ i, Z i)}
    (hr : ∀ i j, Algebra.TensorProduct.map (Pi.evalAlgHom R Z i) (Pi.evalAlgHom R Z j) r = 0) :
    r = 0 := by
  classical
  cases nonempty_fintype ι
  have key (r : (∀ i, Z i) ⊗[R] (∀ i, Z i)) : r = ∑ i, ∑ j,
      _root_.TensorProduct.map (LinearMap.single R Z i) (LinearMap.single R Z j)
        (Algebra.TensorProduct.map (Pi.evalAlgHom R Z i) (Pi.evalAlgHom R Z j) r) := by
    induction r with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [← ha, ← hb]
    | tmul a b =>
      simp [← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  rw [key r]
  simp [hr]

namespace AlgebraicGeometry

section Family

variable {k : CommRingCat.{u}} {R : CommAlgCat.{u} k} {ι : Type u} {Y : ι → CommAlgCat.{u} k}

/-- A flat covering family pulls back. -/
theorem exists_flat_family_baseChange (φ : ∀ i, R ⟶ Y i) (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p) {T : CommAlgCat.{u} k}
    (ψ : R ⟶ T) :
    ∃ (Z : ι → CommAlgCat.{u} k) (χ : ∀ i, T ⟶ Z i) (χ' : ∀ i, Y i ⟶ Z i),
      (∀ i, ψ ≫ χ i = φ i ≫ χ' i) ∧ (∀ i, (χ i).hom.toRingHom.Flat) ∧
      ∀ p, ∃ i q, PrimeSpectrum.comap (χ i).hom.toRingHom q = p := by
  choose Z χ χ' hcomm h₁ h₂ using fun i => exists_flat_baseChange (φ i) ψ (hflat i)
  refine ⟨Z, χ, χ', hcomm, h₁, fun p => ?_⟩
  obtain ⟨i, q, hq⟩ := hsurj (PrimeSpectrum.comap ψ.hom.toRingHom p)
  exact ⟨i, h₂ i p q hq.symm⟩

/-- A functor on algebras is a sheaf for the fpqc topology if its points glue uniquely along finite
flat covering families. -/
theorem isSheaf_affineFpqcTopology_of_flat_family {F : CommAlgCat.{u} k ⥤ Type w}
    (hF : ∀ {R : CommAlgCat.{u} k} {ι : Type u} [Finite ι] {Y : ι → CommAlgCat.{u} k}
      (φ : ∀ i, R ⟶ Y i), (∀ i, (φ i).hom.toRingHom.Flat) →
      (∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p) → ∀ x : ∀ i, F.obj (Y i),
      (∀ i j W (a : Y i ⟶ W) (b : Y j ⟶ W), φ i ≫ a = φ j ≫ b →
        F.map a (x i) = F.map b (x j)) → ∃! t, ∀ i, F.map (φ i) t = x i) :
    Presieve.IsSheaf (affineFpqcTopology k) (unopUnop _ ⋙ F) := by
  intro X S hS x hx
  obtain ⟨ι, _, Y, φ, hmem, hflat, hsurj⟩ := exists_finite_flat_family_of_mem_affineFpqcTopology hS
  obtain ⟨t, ht, huniq⟩ := hF φ hflat hsurj (fun i => x _ (hmem i)) fun i j W a b e =>
    hx a.op b.op (hmem i) (hmem j) (by rw [← op_comp, ← op_comp, e])
  refine ⟨t, fun V f hf => ?_, fun t' ht' => huniq _ fun i => ht' _ (hmem i)⟩
  obtain ⟨Z, χ, χ', hcomm, h₁, h₂⟩ := exists_flat_family_baseChange φ hflat hsurj f.unop
  refine (hF χ h₁ h₂ (fun i => F.map (χ i) (x f hf)) fun i j W a b e => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e]).unique (fun i => ?_) fun i => rfl
  show F.map (χ i) (F.map f.unop t) = F.map (χ i) (x f hf)
  rw [← Functor.map_comp_apply, hcomm, Functor.map_comp_apply, ht]
  exact (hx (χ i).op (χ' i).op hf (hmem i) (Quiver.Hom.unop_inj (hcomm i))).symm

end Family

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Points of `LG/L⁺G` that agree along a finite flat covering family are equal. -/
theorem loopQuotient_ext_of_flat_family {R : CommAlgCat.{u} k} {ι : Type u} [Finite ι]
    {Y : ι → CommAlgCat.{u} k} (φ : ∀ i, R ⟶ Y i) (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p)
    {a b : (loopQuotient k H).obj R}
    (h : ∀ i, (loopQuotient k H).map (φ i) a = (loopQuotient k H).map (φ i) b) : a = b := by
  obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint a
  obtain ⟨T, hT, hT'⟩ := exists_cover_loopQuotientPoint b
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 (loopQuotientSheaf k H).property) (S ⊓ T)
    (GrothendieckTopology.intersection_covering _ hS hT)).isSeparatedFor.ext fun V ψ hψ => ?_
  obtain ⟨g, hg⟩ := hS' _ ψ.unop hψ.1
  obtain ⟨g', hg'⟩ := hT' _ ψ.unop hψ.2
  show (loopQuotient k H).map ψ.unop a = (loopQuotient k H).map ψ.unop b
  rw [hg, hg', loopQuotientPoint_eq_iff]
  obtain ⟨Z, χ, χ', hcomm, h₁, h₂⟩ := exists_flat_family_baseChange φ hflat hsurj ψ.unop
  refine mem_range_toLoopGroup_of_jointlyInjective χ (fun r hr => ?_) fun i => ?_
  · let : ∀ i, Algebra V.unop (Z i) := fun i => (χ i).hom.toRingHom.toAlgebra
    have : ∀ i, Module.Flat V.unop (Z i) := fun i => RingHom.flat_algebraMap_iff.1 (h₁ i)
    exact eq_of_forall_algebraMap_eq h₂ fun i => (hr i).trans (map_zero _).symm
  · rw [map_mul, map_inv]
    refine (loopQuotientPoint_eq_iff k H (Z i) _ _).1 ?_
    rw [← loopQuotientPoint_baseChange, ← loopQuotientPoint_baseChange, ← hg, ← hg',
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, hcomm, Functor.map_comp_apply,
      Functor.map_comp_apply, h]

/-- Base change of the loop of an arc. -/
theorem LoopGroup.map_toLoopGroup {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (a : ArcGroup k H R) :
    LoopGroup.map k H φ (ArcGroup.toLoopGroup k H R a) =
      ArcGroup.toLoopGroup k H S (ArcGroup.map k H φ a) :=
  loopGroupFunctor_map_toLoopGroup k H (CommAlgCat.ofHom φ) a

/-- The base change of a loop depends on the composite map only. -/
theorem LoopGroup.map_map_eq {R S S' T : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing S'] [Algebra k S'] [CommRing T] [Algebra k T] {f : S →ₐ[k] T}
    {i : R →ₐ[k] S} {f' : S' →ₐ[k] T} {i' : R →ₐ[k] S'} (h : ∀ r, f (i r) = f' (i' r))
    (g : LoopGroup k H R) :
    LoopGroup.map k H f (LoopGroup.map k H i g) = LoopGroup.map k H f' (LoopGroup.map k H i' g) :=
  Points.toAlgHom_injective (AlgHom.ext fun _ => HahnSeries.ext (funext fun _ => h _))

section Step

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

/-- The arcs by which the two pullbacks of a loop differ form a one-cocycle. -/
theorem ArcGroup.isCocycle_of_toLoopGroup {g : LoopGroup k H B} {a : ArcGroup k H (B ⊗[A] B)}
    (ha : ArcGroup.toLoopGroup k H _ a =
      (LoopGroup.map k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) g)⁻¹ *
        LoopGroup.map k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) g) :
    ArcGroup.IsCocycle A a := by
  let i₁ : B →ₐ[k] B ⊗[A] B := (includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k
  let i₂ : B →ₐ[k] B ⊗[A] B := (includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k
  have hinj : Function.Injective (ArcGroup.toLoopGroup k H (B ⊗[A] (B ⊗[A] B))) := fun a b h =>
    Points.toAlgHom_injective (AlgHom.ext fun x => HahnSeries.ofPowerSeries_injective
      (congrArg (fun u : LoopGroup k H _ => u.toAlgHom x) h))
  replace ha : ArcGroup.toLoopGroup k H _ a = (LoopGroup.map k H i₁ g)⁻¹ * LoopGroup.map k H i₂ g :=
    ha
  refine hinj ?_
  rw [map_mul, ← LoopGroup.map_toLoopGroup, ← LoopGroup.map_toLoopGroup,
    ← LoopGroup.map_toLoopGroup, ha]
  simp only [map_mul, map_inv]
  rw [LoopGroup.map_map_eq (f := (coface₁₃ A B).restrictScalars k) (i := i₁)
      (f' := (coface₁₂ A B).restrictScalars k) (i' := i₁) (fun r => by simp [i₁]) g,
    LoopGroup.map_map_eq (f := (coface₁₃ A B).restrictScalars k) (i := i₂)
      (f' := (coface₂₃ A B).restrictScalars k) (i' := i₂) (fun r => by simp [i₂]) g,
    LoopGroup.map_map_eq (f := (coface₂₃ A B).restrictScalars k) (i := i₁)
      (f' := (coface₁₂ A B).restrictScalars k) (i' := i₂) (fun r => by simp [i₁, i₂]) g]
  group

/-- If the two pullbacks of a loop `g` over `B` of a smooth group have one class, then there is a
loop over a smooth covering algebra `C` that has the class of `g` over every algebra over `C` and
`B`. -/
theorem exists_smooth_loop [Algebra.Smooth k H] [Module.FaithfullyFlat A B] {g : LoopGroup k H B}
    (hg : loopQuotientPoint k H (CommAlgCat.of k (B ⊗[A] B))
        (LoopGroup.map k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) g) =
      loopQuotientPoint k H (CommAlgCat.of k (B ⊗[A] B))
        (LoopGroup.map k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) g)) :
    ∃ (C : CommAlgCat.{u} k) (ψ : CommAlgCat.of k A ⟶ C) (l : LoopGroup k H C),
      ψ.hom.toRingHom.Smooth ∧ ψ.hom.toRingHom.FaithfullyFlat ∧
      ∀ (W : CommAlgCat.{u} k) (c : C ⟶ W) (b : CommAlgCat.of k B ⟶ W),
        ψ ≫ c = CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ b →
          (loopQuotient k H).map c (loopQuotientPoint k H C l) =
            (loopQuotient k H).map b (loopQuotientPoint k H (CommAlgCat.of k B) g) := by
  obtain ⟨a, ha⟩ := (loopQuotientPoint_eq_iff k H _ _ _).1 hg
  obtain ⟨C, _, _, _, _, hC, hC', e, he⟩ :=
    ArcGroup.exists_cover_map_eq (ArcGroup.isCocycle_of_toLoopGroup ha)
  let j : B →ₐ[k] C ⊗[A] B := (includeRight : B →ₐ[A] C ⊗[A] B).restrictScalars k
  let l' : LoopGroup k H (C ⊗[A] B) :=
    LoopGroup.map k H j g * (ArcGroup.toLoopGroup k H (C ⊗[A] B) e)⁻¹
  obtain ⟨l, hl⟩ := LoopGroup.exists_map_eq (A := C) (g := l') (by
    have h := congrArg (ArcGroup.toLoopGroup k H _) he
    rw [← LoopGroup.map_toLoopGroup, ha, map_mul, map_inv, map_mul, map_inv,
      ← LoopGroup.map_toLoopGroup, ← LoopGroup.map_toLoopGroup,
      LoopGroup.map_map_eq (i := (includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
        (f' := (includeLeft : C ⊗[A] B →ₐ[C] _).restrictScalars k) (i' := j)
        (fun r => by simp [j, Algebra.TensorProduct.one_def]) g,
      LoopGroup.map_map_eq (i := (includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)
        (f' := (includeRight : C ⊗[A] B →ₐ[C] _).restrictScalars k) (i' := j)
        (fun r => by simp [j, Algebra.TensorProduct.one_def]) g, inv_mul_eq_iff_eq_mul] at h
    rw [map_mul, map_mul, map_inv, map_inv, h]
    group)
  let ψ : CommAlgCat.of k A ⟶ CommAlgCat.of k C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C)
  refine ⟨CommAlgCat.of k C, ψ, l, RingHom.smooth_algebraMap.2 hC',
    RingHom.faithfullyFlat_algebraMap_iff.2 hC, fun W c b h => ?_⟩
  let : Algebra A W := (ψ ≫ c).hom.toRingHom.toAlgebra
  have : IsScalarTower k A W := IsScalarTower.of_algebraMap_eq fun r =>
    ((ψ ≫ c).hom.commutes r).symm
  let c' : C →ₐ[A] W := { c.hom with commutes' := fun _ => rfl }
  let b' : B →ₐ[A] W := { b.hom with
    commutes' := fun r => (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) r).symm }
  let m : C ⊗[A] B →ₐ[k] W := (productMap c' b').restrictScalars k
  rw [loopQuotientPoint_baseChange, loopQuotientPoint_baseChange, loopQuotientPoint_eq_iff]
  refine ⟨ArcGroup.map k H m e, ?_⟩
  have hc : LoopGroup.map k H m (LoopGroup.map k H (IsScalarTower.toAlgHom k C _) l) =
      loopBaseChange c l :=
    LoopGroup.map_map_eq (f' := c.hom) (i' := AlgHom.id k C) (fun r => by simp [m, c']) l
  have hb : LoopGroup.map k H m (LoopGroup.map k H j g) = loopBaseChange b g :=
    LoopGroup.map_map_eq (f' := b.hom) (i' := AlgHom.id k B) (fun r => by simp [m, j, b']) g
  rw [← hc, ← hb, hl, map_mul, map_inv, ← LoopGroup.map_toLoopGroup]
  group

/-- **The class of a loop descends along a faithfully flat map**, if the group is smooth. -/
theorem exists_map_eq_loopQuotientPoint [Algebra.Smooth k H] [Module.FaithfullyFlat A B]
    {g : LoopGroup k H B}
    (hg : loopQuotientPoint k H (CommAlgCat.of k (B ⊗[A] B))
        (LoopGroup.map k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) g) =
      loopQuotientPoint k H (CommAlgCat.of k (B ⊗[A] B))
        (LoopGroup.map k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) g)) :
    ∃ t : (loopQuotient k H).obj (CommAlgCat.of k A),
      (loopQuotient k H).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)) t =
        loopQuotientPoint k H (CommAlgCat.of k B) g := by
  obtain ⟨C, ψ, l, hψ, hψ', key⟩ := exists_smooth_loop hg
  let φ : CommAlgCat.of k A ⟶ CommAlgCat.of k B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  have hcov := generate_singleton_mem_affineFppfTopology (k := CommRingCat.of k) ψ hψ'
    hψ.finitePresentation
  have hsheaf := (isSheaf_iff_isSheaf_of_type _ _).1 (loopQuotientSheaf k H).property _ hcov
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_singleton] at hsheaf
  obtain ⟨t, ht, -⟩ := hsheaf (loopQuotientPoint k H C l) fun {Z} p₁ p₂ hp => by
    obtain ⟨V, χ, χ', hcomm, hχ, hχ'⟩ := exists_flat_family_baseChange (ι := PUnit) (fun _ => φ)
      (fun _ => RingHom.flat_algebraMap_iff.2 inferInstance)
      (fun p => ⟨⟨⟩, PrimeSpectrum.comap_surjective_of_faithfullyFlat p⟩) (ψ ≫ p₁.unop)
    refine loopQuotient_ext_of_flat_family χ hχ hχ' fun i => ?_
    show (loopQuotient k H).map (χ i) ((loopQuotient k H).map p₁.unop _) =
      (loopQuotient k H).map (χ i) ((loopQuotient k H).map p₂.unop _)
    have hp' : ψ ≫ p₁.unop = ψ ≫ p₂.unop := congrArg Quiver.Hom.unop hp
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
      key _ (p₁.unop ≫ χ i) (χ' i) ((Category.assoc _ _ _).symm.trans (hcomm i)),
      key _ (p₂.unop ≫ χ i) (χ' i) (by rw [← Category.assoc, ← hp', hcomm])]
  obtain ⟨V, χ, χ', hcomm, hχ, hχ'⟩ := exists_flat_family_baseChange (k := CommRingCat.of k)
    (ι := PUnit) (fun _ => ψ) (fun _ => hψ'.flat)
    (fun p => ⟨⟨⟩, (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hψ').2 p⟩) φ
  refine ⟨t, loopQuotient_ext_of_flat_family χ hχ hχ' fun i => ?_⟩
  rw [← Functor.map_comp_apply, hcomm, Functor.map_comp_apply, ← key _ (χ' i) (χ i) (hcomm i).symm]
  exact congrArg _ ht

end Step

section Family

variable {A ι : Type u} [CommRing A] [Algebra k A] [Finite ι] {S : ι → Type u} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)]

/-- The two pullbacks of a loop over a finite product have one class if those of its components
do. -/
theorem loopQuotientPoint_pullback_eq {l : LoopGroup k H (∀ i, S i)}
    (hl : ∀ i j, loopQuotientPoint k H (CommAlgCat.of k (S i ⊗[A] S j))
        (LoopGroup.map k H ((includeLeft : S i →ₐ[A] S i ⊗[A] S j).restrictScalars k)
          (LoopGroup.map k H (Pi.evalAlgHom k S i) l)) =
      loopQuotientPoint k H (CommAlgCat.of k (S i ⊗[A] S j))
        (LoopGroup.map k H ((includeRight : S j →ₐ[A] S i ⊗[A] S j).restrictScalars k)
          (LoopGroup.map k H (Pi.evalAlgHom k S j) l))) :
    loopQuotientPoint k H (CommAlgCat.of k ((∀ i, S i) ⊗[A] (∀ i, S i))) (LoopGroup.map k H
        ((includeLeft : (∀ i, S i) →ₐ[A] (∀ i, S i) ⊗[A] (∀ i, S i)).restrictScalars k) l) =
      loopQuotientPoint k H (CommAlgCat.of k ((∀ i, S i) ⊗[A] (∀ i, S i))) (LoopGroup.map k H
        ((includeRight : (∀ i, S i) →ₐ[A] (∀ i, S i) ⊗[A] (∀ i, S i)).restrictScalars k) l) := by
  rw [loopQuotientPoint_eq_iff]
  refine mem_range_toLoopGroup_of_jointlyInjective
    (Y := fun q : ι × ι => CommAlgCat.of k (S q.1 ⊗[A] S q.2))
    (fun q => CommAlgCat.ofHom ((Algebra.TensorProduct.map (Pi.evalAlgHom A S q.1)
      (Pi.evalAlgHom A S q.2)).restrictScalars k))
    (fun r hr => eq_zero_of_forall_map_eval_eq_zero fun i j => hr (i, j)) fun q => ?_
  rw [map_mul, map_inv]
  refine (loopQuotientPoint_eq_iff k H _ _ _).1 ?_
  let m : (∀ i, S i) ⊗[A] (∀ i, S i) →ₐ[k] S q.1 ⊗[A] S q.2 := (Algebra.TensorProduct.map
    (Pi.evalAlgHom A S q.1) (Pi.evalAlgHom A S q.2)).restrictScalars k
  have h₁ : LoopGroup.map k H m (LoopGroup.map k H _ l) = _ :=
    LoopGroup.map_map_eq
      (i := (includeLeft : _ →ₐ[A] (∀ i, S i) ⊗[A] (∀ i, S i)).restrictScalars k)
      (f' := (includeLeft : S q.1 →ₐ[A] S q.1 ⊗[A] S q.2).restrictScalars k)
      (i' := Pi.evalAlgHom k S q.1) (fun r => by simp [m]) l
  have h₂ : LoopGroup.map k H m (LoopGroup.map k H _ l) = _ :=
    LoopGroup.map_map_eq
      (i := (includeRight : _ →ₐ[A] (∀ i, S i) ⊗[A] (∀ i, S i)).restrictScalars k)
      (f' := (includeRight : S q.2 →ₐ[A] S q.1 ⊗[A] S q.2).restrictScalars k)
      (i' := Pi.evalAlgHom k S q.2) (fun r => by simp [m]) l
  exact (congrArg (loopQuotientPoint k H _) h₁).trans
    ((hl q.1 q.2).trans (congrArg (loopQuotientPoint k H _) h₂.symm))

variable [Algebra.Smooth k H] [Module.FaithfullyFlat A (∀ i, S i)]

/-- The classes of loops over the members of a finite flat covering family glue. -/
theorem exists_forall_map_eq_loopQuotientPoint (g : ∀ i, LoopGroup k H (S i))
    (hg : ∀ i j, loopQuotientPoint k H (CommAlgCat.of k (S i ⊗[A] S j))
        (LoopGroup.map k H ((includeLeft : S i →ₐ[A] S i ⊗[A] S j).restrictScalars k) (g i)) =
      loopQuotientPoint k H (CommAlgCat.of k (S i ⊗[A] S j))
        (LoopGroup.map k H ((includeRight : S j →ₐ[A] S i ⊗[A] S j).restrictScalars k) (g j))) :
    ∃ t : (loopQuotient k H).obj (CommAlgCat.of k A), ∀ i,
      (loopQuotient k H).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (S i))) t =
        loopQuotientPoint k H (CommAlgCat.of k (S i)) (g i) := by
  obtain ⟨l, hl⟩ := LoopGroup.exists_map_eval_eq g
  obtain ⟨t, ht⟩ := exists_map_eq_loopQuotientPoint (A := A) (g := l)
    (loopQuotientPoint_pullback_eq fun i j => by rw [hl, hl, hg])
  refine ⟨t, fun i => ?_⟩
  have h := congrArg ((loopQuotient k H).map (CommAlgCat.ofHom (Pi.evalAlgHom k S i))) ht
  rw [← Functor.map_comp_apply, loopQuotientPoint_baseChange] at h
  exact h.trans (congrArg _ (hl i))

end Family

/-- **The quotient `LG/L⁺G` of a smooth group is a sheaf for the fpqc topology.** -/
theorem isSheaf_affineFpqcTopology_loopQuotientSheaf [Algebra.Smooth k H] :
    Presieve.IsSheaf (affineFpqcTopology (CommRingCat.of k)) (loopQuotientSheaf k H).obj := by
  refine isSheaf_affineFpqcTopology_of_flat_family (k := CommRingCat.of k) (F := loopQuotient k H)
    fun {R ι _ Y} φ hflat hsurj x hx => ?_
  refine existsUnique_of_exists_of_unique ?_ fun t t' ht ht' =>
    loopQuotient_ext_of_flat_family φ hflat hsurj fun i => (ht i).trans (ht' i).symm
  choose S hS hS' using fun i => exists_cover_loopQuotientPoint (x i)
  choose κ _ Z ψ hmem hψ hψ' using fun i => exists_finite_flat_family_of_mem (hS i)
  choose g hg using fun p : Σ i, κ i => hS' p.1 _ (ψ p.1 p.2) (hmem p.1 p.2)
  let θ (p : Σ i, κ i) : R ⟶ Z p.1 p.2 := φ p.1 ≫ ψ p.1 p.2
  let (p : Σ i, κ i) : Algebra R (Z p.1 p.2) := (θ p).hom.toRingHom.toAlgebra
  have (p : Σ i, κ i) : IsScalarTower k R (Z p.1 p.2) :=
    IsScalarTower.of_algebraMap_eq fun r => ((θ p).hom.commutes r).symm
  have (p : Σ i, κ i) : Module.Flat R (Z p.1 p.2) :=
    RingHom.flat_algebraMap_iff.1 (RingHom.Flat.comp (hflat p.1) (hψ p.1 p.2))
  have : Module.FaithfullyFlat R (∀ p : Σ i, κ i, Z p.1 p.2) := faithfullyFlat_pi fun p => by
    obtain ⟨i, q, rfl⟩ := hsurj p
    obtain ⟨j, r, rfl⟩ := hψ' i q
    exact ⟨⟨i, j⟩, r, rfl⟩
  obtain ⟨t, ht⟩ := exists_forall_map_eq_loopQuotientPoint (A := R)
    (S := fun p : Σ i, κ i => Z p.1 p.2) g fun p q => by
      let a := (includeLeft : Z p.1 p.2 →ₐ[R] (Z p.1 p.2 : Type u) ⊗[R] (Z q.1 q.2 : Type u))
      let b := (includeRight : Z q.1 q.2 →ₐ[R] (Z p.1 p.2 : Type u) ⊗[R] (Z q.1 q.2 : Type u))
      have h := hx _ _ (CommAlgCat.of k ((Z p.1 p.2 : Type u) ⊗[R] (Z q.1 q.2 : Type u)))
        (ψ p.1 p.2 ≫ CommAlgCat.ofHom (a.restrictScalars k))
        (ψ q.1 q.2 ≫ CommAlgCat.ofHom (b.restrictScalars k))
        (CommAlgCat.hom_ext (AlgHom.ext fun r => (a.commutes r).trans (b.commutes r).symm))
      rw [Functor.map_comp_apply, Functor.map_comp_apply, hg p, hg q,
        loopQuotientPoint_baseChange, loopQuotientPoint_baseChange] at h
      exact h
  refine ⟨t, fun i => loopQuotient_ext_of_flat_family (ψ i) (hψ i) (hψ' i) fun j => ?_⟩
  rw [← Functor.map_comp_apply]
  exact (ht ⟨i, j⟩).trans (hg ⟨i, j⟩).symm

end AlgebraicGeometry

end
