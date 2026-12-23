/-
Ind-schemes are sheaves for the fppf topology on affine schemes.
-/
import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Ind-schemes are fppf sheaves

The points of a scheme in algebras descend along finite jointly surjective families of flat maps.
As every fppf covering of an affine scheme contains such a family, a filtered union of schemes
along closed immersions is a sheaf for the fppf topology on affine schemes.

## Main results

* `AlgebraicGeometry.existsUnique_schemePoint`: descent of points of a scheme.
* `AlgebraicGeometry.IsIndPresentation.isSheaf`: an ind-scheme is an fppf sheaf.
-/

noncomputable section

universe u w

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite jointly surjective family of flat maps of affine schemes is an fpqc covering. -/
theorem ofArrows_mem_fpqcTopology {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (X : ι → CommRingCat.{u}) (f : ∀ i, Spec (X i) ⟶ Spec R) (idx : Spec R → ι)
    (covers : ∀ x, x ∈ Set.range (f (idx x))) (hf : ∀ i, Flat (f i)) :
    Sieve.ofArrows (fun i => Spec (X i)) f ∈ Scheme.fpqcTopology (Spec R) := by
  let 𝒰 : (Spec R).AffineCover @Flat := ⟨ι, X, f, idx, covers, hf⟩
  have : Finite 𝒰.I₀ := ‹Finite ι›
  exact Scheme.Cover.mem_propQCTopology 𝒰.cover

variable {k : CommRingCat.{u}}

/-- Points of a scheme descend along a finite jointly surjective family of flat algebra maps. -/
theorem existsUnique_schemePoint (Z : Over (Spec k)) {R : CommAlgCat.{u} k} {ι : Type u}
    [Finite ι] {Y : ι → CommAlgCat.{u} k} (φ : ∀ i, R ⟶ Y i)
    (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p)
    (z : ∀ i, ((Scheme.schemePoints k).obj Z).obj (Y i))
    (hz : ∀ i j (W : CommAlgCat.{u} k) (a : Y i ⟶ W) (b : Y j ⟶ W), φ i ≫ a = φ j ≫ b →
      ((Scheme.schemePoints k).obj Z).map a (z i) =
        ((Scheme.schemePoints k).obj Z).map b (z j)) :
    ∃! t, ∀ i, ((Scheme.schemePoints k).obj Z).map (φ i) t = z i := by
  choose idx q hq using hsurj
  let X : ι → Scheme.{u} := fun i => Spec (.of (Y i))
  let f : ∀ i, X i ⟶ Spec (.of R) := fun i => Spec.map (CommRingCat.ofHom (φ i).hom.toRingHom)
  have hmem : Sieve.ofArrows X f ∈ Scheme.fpqcTopology (Spec (.of R)) :=
    ofArrows_mem_fpqcTopology (fun i => .of (Y i)) f idx (fun x => ⟨q x, hq x⟩)
      fun i => (HasRingHomProperty.Spec_iff (P := @Flat)).2 (hflat i)
  have hsheaf : ∀ T : Scheme.{u}, Presieve.IsSheafFor (yoneda.obj T) (Presieve.ofArrows X f) :=
    fun T => (Presieve.isSheafFor_iff_generate _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fpqcTopology)
        (yoneda.obj T) _ hmem)
  have hcompat : Presieve.Arrows.Compatible (yoneda.obj Z.left) f fun i => (z i).left := by
    intro i j W gi gj hg
    refine W.affineCover.hom_ext _ _ fun m => ?_
    suffices h : ∀ (B : CommRingCat.{u}) (a : Spec B ⟶ W),
        a ≫ gi ≫ (z i).left = a ≫ gj ≫ (z j).left from h _ (W.affineCover.f m)
    intro B a
    have hi := Spec.map_preimage (a ≫ gi)
    have hj := Spec.map_preimage (a ≫ gj)
    set p := Spec.preimage (a ≫ gi)
    set p' := Spec.preimage (a ≫ gj)
    let : Algebra k B := (p.hom.comp (algebraMap k (Y i))).toAlgebra
    have hφ : p.hom.comp (φ i).hom.toRingHom = p'.hom.comp (φ j).hom.toRingHom := by
      have : CommRingCat.ofHom (φ i).hom.toRingHom ≫ p = CommRingCat.ofHom (φ j).hom.toRingHom ≫ p' :=
        Spec.map_injective (by
          rw [Spec.map_comp, Spec.map_comp, hi, hj]
          exact (Category.assoc _ _ _).trans
            ((congrArg (a ≫ ·) hg).trans (Category.assoc _ _ _).symm))
      exact congrArg CommRingCat.Hom.hom this
    let χ : Y i ⟶ CommAlgCat.of k B := CommAlgCat.ofHom { (p.hom : _ →+* _) with commutes' := fun _ => rfl }
    have hp' : ∀ c, p'.hom (algebraMap k (Y j) c) = p.hom (algebraMap k (Y i) c) := fun c =>
      (congrArg p'.hom ((φ j).hom.commutes c)).symm.trans
        ((DFunLike.congr_fun hφ (algebraMap k R c)).symm.trans
          (congrArg p.hom ((φ i).hom.commutes c)))
    let χ' : Y j ⟶ CommAlgCat.of k B := CommAlgCat.ofHom
      { (p'.hom : _ →+* _) with commutes' := hp' }
    have := congrArg CommaMorphism.left (hz i j _ χ χ'
      (CommAlgCat.hom_ext (AlgHom.ext fun r => DFunLike.congr_fun hφ r)))
    change Spec.map p ≫ (z i).left = Spec.map p' ≫ (z j).left at this
    rw [hi, hj] at this
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
  obtain ⟨t, ht, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ f).1 (hsheaf Z.left) _ hcompat
  have htb : t ≫ Z.hom = ((algSpec k).obj (op R)).hom := by
    refine ((hsheaf (Spec k)).isSeparatedFor.ext fun W g hg => ?_)
    cases hg with
    | mk i =>
      show f i ≫ t ≫ Z.hom = f i ≫ ((algSpec k).obj (op R)).hom
      rw [← Category.assoc]
      rw [show f i ≫ t = (z i).left from ht i]
      exact (Over.w (z i)).trans (Over.w ((algSpec k).map (φ i).op)).symm
  exact ⟨Over.homMk t htb, fun i => Over.OverMorphism.ext (ht i),
    fun t' ht' => Over.OverMorphism.ext (huniq _ fun i => congrArg CommaMorphism.left (ht' i))⟩

namespace IsIndPresentation

variable {F : CommAlgCat.{u} k ⥤ Type (max u w)} {J : Type u} [SmallCategory J] [IsFiltered J]
  {Z : J ⥤ Over (Spec k)} {ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F}
  (hι : IsIndPresentation Z ι)
include hι

/-- Finitely many points come from one member. -/
theorem exists_common {κ : Type*} [Finite κ] (R : κ → CommAlgCat.{u} k)
    (x : ∀ i, F.obj (R i)) : ∃ j, ∀ i, ∃ z, (ι j).app (R i) z = x i := by
  choose j z hz using fun i => hι.exists_preimage (R i) (x i)
  classical
  have := Fintype.ofFinite κ
  obtain ⟨J₀, hJ⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  refine ⟨J₀, fun i => ?_⟩
  obtain ⟨f⟩ := hJ (Finset.mem_image_of_mem j (Finset.mem_univ i))
  refine ⟨(Functor.whiskerRight ((Scheme.schemePoints k).map (Z.map f)) uliftFunctor.{w}).app
    (R i) (z i), ?_⟩
  rw [← hz i]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hι.naturality f) (R i)) (z i)

/-- Points with equal images along a finite flat covering family are equal. -/
theorem ext_of_flat_family {R : CommAlgCat.{u} k} {κ : Type u} [Finite κ]
    {Y : κ → CommAlgCat.{u} k} (φ : ∀ i, R ⟶ Y i) (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p) {a b : F.obj R}
    (h : ∀ i, F.map (φ i) a = F.map (φ i) b) : a = b := by
  obtain ⟨j, hj⟩ := hι.exists_common (fun _ : ULift.{u} Bool => R)
    (fun c => if c.down then a else b)
  obtain ⟨za, hza⟩ : ∃ z, (ι j).app R z = a := by simpa using hj ⟨true⟩
  obtain ⟨zb, hzb⟩ : ∃ z, (ι j).app R z = b := by simpa using hj ⟨false⟩
  have key : za.down = zb.down := by
    refine (existsUnique_schemePoint (Z.obj j) φ hflat hsurj
      (fun i => ((Scheme.schemePoints k).obj (Z.obj j)).map (φ i) za.down)
      fun i i' W c d e => ?_).unique (fun i => rfl) fun i => ?_
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e]
    · have h1 : (ι j).app (Y i) ⟨((Scheme.schemePoints k).obj (Z.obj j)).map (φ i) za.down⟩ =
          F.map (φ i) a := hza ▸ NatTrans.naturality_apply (ι j) (φ i) za
      have h2 : (ι j).app (Y i) ⟨((Scheme.schemePoints k).obj (Z.obj j)).map (φ i) zb.down⟩ =
          F.map (φ i) b := hzb ▸ NatTrans.naturality_apply (ι j) (φ i) zb
      exact congrArg ULift.down (hι.injective j (Y i) ((h1.trans (h i)).trans h2.symm)).symm
  rw [← hza, ← hzb, ULift.down_injective key]

/-- The points of an ind-scheme glue along a sieve that contains a finite flat covering family. -/
theorem isSheafFor_of_flat_family {T : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve T} {κ : Type u} [Finite κ]
    {Y : κ → CommAlgCat.{u} k} (φ : ∀ i, T.unop ⟶ Y i) (hmem : ∀ i, S (φ i).op)
    (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p) :
    Presieve.IsSheafFor (unopUnop _ ⋙ F) S.arrows := by
  intro x hx
  obtain ⟨j, hj⟩ := hι.exists_common Y fun i => x _ (hmem i)
  choose z hz using hj
  have hnat : ∀ {A B : CommAlgCat.{u} k} (a : A ⟶ B) (y), F.map a ((ι j).app A y) =
      (ι j).app B ⟨((Scheme.schemePoints k).obj (Z.obj j)).map a y.down⟩ := fun a y =>
    (NatTrans.naturality_apply (ι j) a y).symm
  obtain ⟨t, ht, -⟩ := existsUnique_schemePoint (Z.obj j) φ hflat hsurj (fun i => (z i).down)
    fun i i' W a b e => congrArg ULift.down (hι.injective j W (a₁ := ⟨_⟩) (a₂ := ⟨_⟩) (by
      rw [← hnat, ← hnat, hz, hz]
      exact hx a.op b.op (hmem i) (hmem i') (by rw [← op_comp, ← op_comp, e])))
  refine ⟨(ι j).app _ ⟨t⟩, fun V f hf => ?_, fun b hb => hι.ext_of_flat_family φ hflat hsurj
    fun i => ?_⟩
  · let : Algebra T.unop V.unop := f.unop.hom.toRingHom.toAlgebra
    let : ∀ i, Algebra T.unop (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
    have : IsScalarTower k T.unop V.unop :=
      IsScalarTower.of_algebraMap_eq fun c => (f.unop.hom.commutes c).symm
    have : ∀ i, IsScalarTower k T.unop (Y i) := fun i =>
      IsScalarTower.of_algebraMap_eq fun c => ((φ i).hom.commutes c).symm
    have : ∀ i, Module.Flat T.unop (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
    refine hι.ext_of_flat_family
      (Y := fun i => CommAlgCat.of k ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)))
      (fun i => CommAlgCat.ofHom ((IsScalarTower.toAlgHom V.unop V.unop
        ((V.unop : Type u) ⊗[T.unop] (Y i : Type u))).restrictScalars k))
      (fun i => RingHom.flat_algebraMap_iff.2
        (inferInstanceAs (Module.Flat V.unop ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)))))
      (fun p => ?_) fun i => ?_
    · obtain ⟨i, q, hq⟩ := hsurj (PrimeSpectrum.comap (algebraMap T.unop V.unop) p)
      obtain ⟨r, hr, -⟩ := exists_prime_tensorProduct p q hq.symm
      exact ⟨i, r, hr⟩
    · let χ : V.unop ⟶ CommAlgCat.of k ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)) :=
        CommAlgCat.ofHom ((IsScalarTower.toAlgHom V.unop V.unop _).restrictScalars k)
      let χ' : Y i ⟶ CommAlgCat.of k ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)) :=
        CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
          (Y i : Type u) →ₐ[T.unop] (V.unop : Type u) ⊗[T.unop] (Y i : Type u)).restrictScalars k)
      have hcomm : f.unop ≫ χ = φ i ≫ χ' := by
        ext r
        exact ((Algebra.TensorProduct.includeLeft :
          (V.unop : Type u) →ₐ[T.unop] (V.unop : Type u) ⊗[T.unop] (Y i : Type u)).commutes r).trans
          ((Algebra.TensorProduct.includeRight : (Y i : Type u) →ₐ[T.unop]
            (V.unop : Type u) ⊗[T.unop] (Y i : Type u)).commutes r).symm
      have hxx := hx χ.op χ'.op hf (hmem i) (Quiver.Hom.unop_inj hcomm)
      refine Eq.trans ?_ hxx.symm
      show F.map χ (F.map f.unop ((ι j).app T.unop ⟨t⟩)) = F.map χ' (x _ (hmem i))
      rw [← Functor.map_comp_apply, hcomm, Functor.map_comp_apply]
      exact congrArg (F.map χ') ((hnat (φ i) ⟨t⟩).trans
        ((congrArg (fun y => (ι j).app (Y i) ⟨y⟩) (ht i)).trans (hz i)))
  · refine (hb _ (hmem i)).trans ?_
    exact ((hnat (φ i) ⟨t⟩).trans ((congrArg (fun y => (ι j).app (Y i) ⟨y⟩) (ht i)).trans
      (hz i))).symm

/-- **An ind-scheme is a sheaf for the fppf topology.** -/
theorem isSheaf : Presieve.IsSheaf (affineFppfTopology k) (unopUnop _ ⋙ F) := fun _ _ hS ↦
  let ⟨_, _, _, φ, hmem, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  hι.isSheafFor_of_flat_family φ hmem hflat hsurj

end IsIndPresentation

end AlgebraicGeometry

end
