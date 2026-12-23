import Canon.DerivedGeometry.ModuleDescent
import Canon.Lemmas.DerivedGeometry.ModuleDescentFlat
import Canon.Lemmas.DerivedGeometry.ModuleDescentProjective
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-!
# Tests for descent data of modules

* `isPullback_overlap`, `isPullback_tripleOverlap`: the fibre products are those of simplicial sets.
* `exists_isEquivalence_descentData`, `exists_isEquivalence_descentData'`: along affine schemes
  over an affine scheme the descent data are Mathlib's, so isomorphisms of the pullbacks to the
  fibre products with the cocycle condition.
* `exists_pullsBack`: along every atlas the pullbacks of a module over the ground ring, with the
  canonical isomorphisms, form a descent datum.
* `PullsBack.isEquivalence`: faithfully flat descent.  Along `Spec A → Spec k`, for `A` faithfully
  flat over `k`, the pullback of modules is an equivalence with the category of descent data; so
  maps of modules glue (`PullsBack.existsUnique_map`).
* `twist k d`: the sheaf `O(d)` on the projective line.  On the overlap of the two affine lines it
  is glued by `t ^ (-d)` (`twist_glue`), and its sections are the polynomials of degree at most `d`
  (`exists_section_twist_iff`, `twist_hom_ext`).
* `iso_self`, `iso_comp_iso`, `map_hom_eq_zero`: on a diagonal point the isomorphism is the
  identity, exchanging two points inverts it, and over a common point a map that vanishes on one
  affine vanishes on the other.
* `eq_one_of_glue_eq_smul`: a free module of rank one, glued by a constant other than one, violates
  the cocycle condition.
* `iso_oneTmul_of_edges`, `iso_oneTmul_swap`: the isomorphisms are constant along maps of points,
  so along a loop of order two they are an involution, as for modules on a classifying stack.
-/

namespace DerivedGeometry.ModuleDescentSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open scoped ChangeOfRings

universe u

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (u : ι → Y _⦋0⦌)

/-- The summands of `U ×_Y U` are fibre products. -/
theorem isPullback_overlap (i j : ι) :
    IsPullback ((overlap u i j).ι ≫ snd _ _ ≫ fst _ _) ((overlap u i j).ι ≫ snd _ _ ≫ snd _ _)
      (atlasMap u i) (atlasMap u j) where
  w := by
    ext n ⟨w, h₁, h₂⟩
    exact h₁.trans h₂.symm
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => Subcomplex.lift (lift (s.fst ≫ atlasMap u i) (lift s.fst s.snd)) (by
      rintro n _ ⟨x, rfl⟩
      exact ⟨rfl, (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x).symm⟩))
    (fun s => rfl) (fun s => rfl)
    (fun s m h₁ h₂ => by
      ext n x
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x
      exact Subtype.ext (Prod.ext ((m.app n x).2.1.symm.trans (congrArg ((atlasMap u i).app n) e₁))
        (Prod.ext e₁ e₂)))⟩

/-- The summands of `U ×_Y U ×_Y U` are fibre products. -/
theorem isPullback_tripleOverlap (i j l : ι) :
    IsPullback
      (Subcomplex.lift ((tripleOverlap u i j l).ι ≫
          lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))) (by
        rintro n _ ⟨⟨w, h₁, h₂, h₃⟩, rfl⟩
        exact ⟨h₁, h₂⟩) : (tripleOverlap u i j l : SSet.{u + 1}) ⟶ overlap u i j)
      ((tripleOverlap u i j l).ι ≫ snd _ _ ≫ snd _ _ ≫ snd _ _)
      ((overlap u i j).ι ≫ fst _ _) (atlasMap u l) where
  w := by
    ext n ⟨w, h₁, h₂, h₃⟩
    exact h₃.symm
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => Subcomplex.lift (lift (s.fst ≫ (overlap u i j).ι ≫ fst _ _)
        (lift (s.fst ≫ (overlap u i j).ι ≫ snd _ _ ≫ fst _ _)
          (lift (s.fst ≫ (overlap u i j).ι ≫ snd _ _ ≫ snd _ _) s.snd))) (by
      rintro n _ ⟨x, rfl⟩
      exact ⟨(s.fst.app n x).2.1, (s.fst.app n x).2.2,
        (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x).symm⟩))
    (fun s => rfl) (fun s => rfl)
    (fun s m h₁ h₂ => by
      ext n x
      have e₁ := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x)
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x
      have a₁ : (m.app n x).1.1 = (s.fst.app n x).1.1 := congrArg Prod.fst e₁
      have a₂ : (m.app n x).1.2.1 = (s.fst.app n x).1.2.1 := congrArg (fun w => w.2.1) e₁
      have a₃ : (m.app n x).1.2.2.1 = (s.fst.app n x).1.2.2 := congrArg (fun w => w.2.2) e₁
      exact Subtype.ext (Prod.ext a₁ (Prod.ext a₂ (Prod.ext a₃ e₂))))⟩

/-- The first two points of a common point of three members of the atlas. -/
noncomputable def firstTwo (i j l : ι) : (tripleOverlap u i j l : SSet.{u + 1}) ⟶ overlap u i j :=
  Subcomplex.lift ((tripleOverlap u i j l).ι ≫
      lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))) (by
    rintro n _ ⟨⟨w, h₁, h₂, h₃⟩, rfl⟩
    exact ⟨h₁, h₂⟩)

/-- The third point of a common point of three members of the atlas. -/
noncomputable def lastOne (i j l : ι) :
    (tripleOverlap u i j l : SSet.{u + 1}) ⟶ altSlice (const (u l) : Δ[0] ⟶ Y) :=
  (tripleOverlap u i j l).ι ≫ snd _ _ ≫ snd _ _ ≫ snd _ _

/-- The same fibre product, with its projections by name. -/
theorem isPullback_firstTwo (i j l : ι) :
    IsPullback (firstTwo u i j l) (lastOne u i j l) ((overlap u i j).ι ≫ fst _ _) (atlasMap u l) :=
  isPullback_tripleOverlap u i j l

variable [Fact (leftFibrations q)]

/-- At a diagonal point the isomorphism is the identity. -/
theorem iso_self (D : ModuleDescentDatum π q u) (i : ι) (z : Y _⦋0⦌) (x : PointOver u i z) :
    (D.iso i i z x x).hom = 𝟙 _ := by
  rw [← cancel_epi (D.iso i i z x x).hom, Category.comp_id]
  exact (D.cocycle i i i ⟨(z, x.1, x.1, x.1), x.2, x.2, x.2⟩).symm

/-- Exchanging the two points inverts the isomorphism. -/
theorem iso_comp_iso (D : ModuleDescentDatum π q u) (i j : ι) (z : Y _⦋0⦌) (x : PointOver u i z)
    (y : PointOver u j z) : (D.iso i j z x y).hom ≫ (D.iso j i z y x).hom = 𝟙 _ :=
  (D.cocycle i j i ⟨(z, x.1, y.1, x.1), x.2, y.2, x.2⟩).symm.trans (iso_self π q u D i z x)

theorem eq_one_of_smul_oneTmul {R : Type u} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R)
    {M : ModuleCat.{u} R} {m : M} (hm : Function.Bijective (LinearMap.toSpanSingleton R M m))
    {a : R} (ha : ModuleCat.oneTmul f M m = a • ModuleCat.oneTmul f M m) : a = 1 := by
  subst hf
  refine hm.1 (((ModuleCat.isSemilinearBaseChange_oneTmul (RingHom.id R) M).bijective
    (φ := RingHom.id R) Function.bijective_id).1 ?_)
  exact ((ModuleCat.oneTmul (RingHom.id R) M).map_smulₛₗ a m).trans
    (ha.symm.trans (congrArg _ (one_smul _ m).symm))

/-- A free module of rank one is not glued by a constant other than one: this violates the cocycle
condition. -/
theorem eq_one_of_glue_eq_smul (D : ModuleDescentDatum π q u) (i : ι) (m : D.obj i)
    (hm : Function.Bijective (LinearMap.toSpanSingleton (pointRing π q (u i)) (D.obj i) m)) (c : k)
    (h : ∀ w, (D.glue i i w).hom
        (ModuleCat.oneTmul (projectionMap π q u (overlap.fst w)) (D.obj i) m) =
      algebraMap k (pointRing π q w.1.1) c •
        ModuleCat.oneTmul (projectionMap π q u (overlap.snd w)) (D.obj i) m) :
    algebraMap k (pointRing π q (u i)) c = 1 := by
  obtain ⟨x, hx, -⟩ := existsUnique_slicePoint (SSet.Edge.id (u i))
  have hx₀ := forget_eq_of_slicePointEdge _ hx
  let y : PointOver u i (u i) := ⟨x, hx₀⟩
  have hp : pointMap π q (SSet.Edge.id (u i)) = 𝟙 (pointRing π q (u i)) :=
    (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  have hf : projectionMap π q u y = RingHom.id _ :=
    (congrArg (fun e => (pointMap π q e).hom.toRingHom) (SSet.Edge.ext hx)).trans
      (congrArg (fun f : pointRing π q (u i) ⟶ pointRing π q (u i) => f.hom.toRingHom) hp)
  refine eq_one_of_smul_oneTmul hf hm (Eq.trans ?_ (h ⟨(_, x, x), hx₀, hx₀⟩))
  exact (ConcreteCategory.congr_hom (iso_self π q u D i _ y) _).symm

/-- Along edges of two legs over one map of points the isomorphisms correspond on the `1 ⊗ m`. -/
theorem iso_oneTmul_of_edges (D : ModuleDescentDatum π q u) {i : ι} {z z' : Y _⦋0⦌}
    (x y : PointOver u i z) (x' y' : PointOver u i z') (e₁ : SSet.Edge x.1 x'.1)
    (e₂ : SSet.Edge y.1 y'.1)
    (he : (e₁.map (atlasMap u i)).edge = (e₂.map (atlasMap u i)).edge) (m n : D.obj i)
    (h : (D.iso i i z x y).hom (ModuleCat.oneTmul (projectionMap π q u x) (D.obj i) m) =
      ModuleCat.oneTmul (projectionMap π q u y) (D.obj i) n) :
    (D.iso i i z' x' y').hom (ModuleCat.oneTmul (projectionMap π q u x') (D.obj i) m) =
      ModuleCat.oneTmul (projectionMap π q u y') (D.obj i) n := by
  have hn := fun E h₁ h₂ ↦ DescentPullback.iso_oneTmul_of_overEdges D x y x' y' e₁ e₂ E h₁ h₂ m
  obtain ⟨x, rfl⟩ := x
  obtain ⟨x', rfl⟩ := x'
  refine (hn (e₁.map (atlasMap u i)) rfl he.symm).trans ((congrArg _ h).trans ?_)
  exact DescentPullback.baseMap_oneTmul _ (D.obj i) n

/-- When maps of points over one edge exchange two legs, the isomorphism between them is an
involution: the gluing along a loop of order two. -/
theorem iso_oneTmul_swap (D : ModuleDescentDatum π q u) {i : ι} {z : Y _⦋0⦌}
    (x y : PointOver u i z) (e₁ : SSet.Edge x.1 y.1) (e₂ : SSet.Edge y.1 x.1)
    (he : (e₁.map (atlasMap u i)).edge = (e₂.map (atlasMap u i)).edge) (m n : D.obj i)
    (h : (D.iso i i z x y).hom (ModuleCat.oneTmul (projectionMap π q u x) (D.obj i) m) =
      ModuleCat.oneTmul (projectionMap π q u y) (D.obj i) n) :
    (D.iso i i z x y).hom (ModuleCat.oneTmul (projectionMap π q u x) (D.obj i) n) =
      ModuleCat.oneTmul (projectionMap π q u y) (D.obj i) m := by
  have h' := iso_oneTmul_of_edges π q u D x y y x e₁ e₂ he m n h
  refine (congrArg (D.iso i i z x y).hom h'.symm).trans ?_
  refine (ConcreteCategory.congr_hom
    (D.cocycle i i i ⟨(z, y.1, x.1, y.1), y.2, x.2, y.2⟩) _).symm.trans ?_
  exact ConcreteCategory.congr_hom (iso_self π q u D i z y) _

/-- Over a common point of two affines of the atlas, a map of descent data that vanishes on the
one vanishes on the other. -/
theorem map_hom_eq_zero {M N : ModuleDescentDatum π q u} (h : M ⟶ N) (i j : ι) (z : Y _⦋0⦌)
    (x : PointOver u i z) (y : PointOver u j z)
    (hi : (ModuleCat.extendScalars (projectionMap π q u x)).map (h.hom i) = 0) :
    (ModuleCat.extendScalars (projectionMap π q u y)).map (h.hom j) = 0 := by
  rw [← cancel_epi (M.iso i j z x y).hom, Limits.comp_zero]
  exact (h.comm i j ⟨(z, x.1, y.1), x.2, y.2⟩).symm.trans
    ((congrArg (· ≫ (N.iso i j z x y).hom) hi).trans Limits.zero_comp)

section Pullback

/-- The module of a descent datum on one affine of the atlas. -/
noncomputable def member (i : ι) :
    ModuleDescentDatum π q u ⥤ ModuleCat.{u} (pointRing π q (u i)) where
  obj D := D.obj i
  map f := f.hom i

/-- The functor `F` sends the modules over the ground ring to their pullbacks to the affines of the
atlas, with the canonical isomorphisms on the overlaps. -/
def PullsBack (F : ModuleCat.{u} k ⥤ ModuleDescentDatum π q u) : Prop :=
  ∃ e : ∀ i, ModuleCat.extendScalars (algebraMap k (pointRing π q (u i))) ≅ F ⋙ member π q u i,
    ∀ (M : ModuleCat.{u} k) (m : M) (i j : ι) (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌),
      ((F.obj M).glue i j w).hom
          ((1 : pointRing π q w.1.1) ⊗ₜ[pointRing π q (u i),projectionMap π q u (overlap.fst w)]
            (e i).hom.app M ((1 : pointRing π q (u i)) ⊗ₜ[k,algebraMap k _] m)) =
        (1 : pointRing π q w.1.1) ⊗ₜ[pointRing π q (u j),projectionMap π q u (overlap.snd w)]
          (e j).hom.app M ((1 : pointRing π q (u j)) ⊗ₜ[k,algebraMap k _] m)

theorem pullsBack_groundFunctor : PullsBack π q u (groundFunctor π q u) :=
  ⟨fun _ => Iso.refl _, fun M m _ _ w => groundDatum_glue π q u M w m⟩

/-- The pullbacks of modules over the ground ring form descent data along every atlas. -/
theorem exists_pullsBack : ∃ F : ModuleCat.{u} k ⥤ ModuleDescentDatum π q u, PullsBack π q u F :=
  ⟨_, pullsBack_groundFunctor π q u⟩

variable {π q u} in
/-- Isomorphisms of the modules that commute with the gluing are one of descent data. -/
private noncomputable def datumIso {M N : ModuleDescentDatum π q u} (e : ∀ i, M.obj i ≅ N.obj i)
    (h : ∀ (i j : ι) (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌),
      (ModuleCat.extendScalars (projectionMap π q u (overlap.fst w))).map (e i).hom ≫
          (N.glue i j w).hom =
        (M.glue i j w).hom ≫
          (ModuleCat.extendScalars (projectionMap π q u (overlap.snd w))).map (e j).hom) :
    M ≅ N where
  hom := { hom := fun i => (e i).hom, comm := h }
  inv :=
    { hom := fun i => (e i).inv
      comm := fun i j w =>
        (Iso.inv_comp_eq ((ModuleCat.extendScalars
          (projectionMap π q u (overlap.fst w))).mapIso (e i))).2
          (((Iso.eq_comp_inv ((ModuleCat.extendScalars
            (projectionMap π q u (overlap.snd w))).mapIso (e j))).2 (h i j w).symm).trans
              (Category.assoc _ _ _)) }
  hom_inv_id := ModuleDescentDatum.Hom.ext (funext fun i => (e i).hom_inv_id)
  inv_hom_id := ModuleDescentDatum.Hom.ext (funext fun i => (e i).inv_hom_id)

variable {π q u} in
/-- The pullback of modules is determined up to isomorphism. -/
theorem PullsBack.nonempty_iso {F G : ModuleCat.{u} k ⥤ ModuleDescentDatum π q u}
    (hF : PullsBack π q u F) (hG : PullsBack π q u G) : Nonempty (F ≅ G) := by
  have h {F : ModuleCat.{u} k ⥤ ModuleDescentDatum π q u} (hF : PullsBack π q u F) :
      Nonempty (groundFunctor π q u ≅ F) := by
    obtain ⟨e, he⟩ := hF
    refine ⟨NatIso.ofComponents (fun M => datumIso (fun i => (e i).app M)
      fun i j w => ?_) fun f => ModuleDescentDatum.Hom.ext (funext fun i => (e i).hom.naturality f)⟩
    refine ModuleCat.hom_ext (((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (overlap.fst w)) _).compAlong
        (ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k _) M) rfl).hom_ext fun m => ?_)
    refine (congrArg ((F.obj M).glue i j w).hom
      (ModuleCat.ExtendScalars.map_tmul _ _ 1 _)).trans ((he M m i j w).trans ?_)
    refine Eq.trans ?_ (congrArg _ (groundDatum_glue π q u M w m)).symm
    exact (ModuleCat.ExtendScalars.map_tmul _ _ 1 _).symm
  exact ⟨(h hF).some.symm ≪≫ (h hG).some⟩

/-- **Faithfully flat descent**: for `A` faithfully flat over `k`, the descent data along
`Spec A → Spec k` are the pullbacks of the modules over `k`. -/
theorem PullsBack.isEquivalence {A : Type u} [CommRing A] [Algebra k A] [Module.FaithfullyFlat k A]
    {F : ModuleCat.{u} k ⥤ ModuleDescentDatum (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _)
      (nerveEquiv.symm ∘ fun _ : PUnit.{u + 2} => CommAlgCat.of k A)}
    (hF : PullsBack _ _ _ F) : F.IsEquivalence := by
  obtain ⟨e⟩ := (pullsBack_groundFunctor _ _ _).nonempty_iso hF
  have : (groundFunctor (𝟙 _) (𝟙 _) (nerveEquiv.symm ∘ fun _ : PUnit.{u + 2} =>
    CommAlgCat.of k A)).IsEquivalence := ModuleDescent.isEquivalence_groundFunctor k A
  exact Functor.isEquivalence_of_iso e

/-- So maps of modules glue: a map of the pullbacks that commutes with the isomorphisms on the
overlap comes from exactly one map over `k`. -/
theorem PullsBack.existsUnique_map {A : Type u} [CommRing A] [Algebra k A]
    [Module.FaithfullyFlat k A] {F : ModuleCat.{u} k ⥤ ModuleDescentDatum
      (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (nerveEquiv.symm ∘ fun _ : PUnit.{u + 2} =>
        CommAlgCat.of k A)} (hF : PullsBack _ _ _ F) {M N : ModuleCat.{u} k}
    (f : F.obj M ⟶ F.obj N) : ∃! g : M ⟶ N, F.map g = f :=
  have := hF.isEquivalence
  ⟨F.preimage f, F.map_preimage f, fun _ hg => F.map_injective (hg.trans (F.map_preimage f).symm)⟩

end Pullback

section Affine

/-- Along affine schemes over an affine scheme, descent data are Mathlib's descent data of modules,
with the same modules and maps. -/
theorem exists_isEquivalence_descentData (X : ι → CommAlgCat.{u} k) :
    ∃ F : ((unopUnop (CommAlgCat.{u} k) ⋙
          forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).toPseudofunctor.comp
            CommRingCat.moduleCatExtendScalarsPseudofunctor).DescentData
          (fun i => (CommAlgCat.ofHom (Algebra.ofId k (X i))).op) ⥤
        ModuleDescentDatum (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (nerveEquiv.symm ∘ X),
      F.IsEquivalence ∧ (∀ E i, (F.obj E).obj i = E.obj i) ∧
        ∀ {E E'} (f : E ⟶ E') i, HEq ((F.map f).hom i) (f.hom i) :=
  ⟨ModuleDescent.ofDescentData, ModuleDescent.isEquivalence_ofDescentData, fun _ _ => rfl,
    fun _ _ => HEq.rfl⟩

/-- So they are families of modules with isomorphisms of their pullbacks to the fibre products that
satisfy the cocycle condition on the triple ones. -/
theorem exists_isEquivalence_descentData' (X : ι → CommAlgCat.{u} k)
    (P : ∀ i j, Limits.ChosenPullback (CommAlgCat.ofHom (Algebra.ofId k (X i))).op
      (CommAlgCat.ofHom (Algebra.ofId k (X j))).op)
    (T : ∀ i j l, Limits.ChosenPullback₃ (P i j) (P j l) (P i l)) :
    ∃ F : ((unopUnop (CommAlgCat.{u} k) ⋙
          forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).toPseudofunctor.comp
            CommRingCat.moduleCatExtendScalarsPseudofunctor).DescentData' P T ⥤
        ModuleDescentDatum (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (nerveEquiv.symm ∘ X),
      F.IsEquivalence ∧ (∀ E i, (F.obj E).obj i = E.obj i) ∧
        ∀ {E E'} (f : E ⟶ E') i, HEq ((F.map f).hom i) (f.hom i) :=
  have := ModuleDescent.isEquivalence_ofDescentData (X := X)
  ⟨(Pseudofunctor.DescentData'.descentDataEquivalence _ P T).functor ⋙ ModuleDescent.ofDescentData,
    Functor.isEquivalence_trans _ _, fun _ _ => rfl, fun _ _ => HEq.rfl⟩

end Affine

section ProjectiveLine

open Polynomial

variable (k)

/-- The functor of points of the projective line: quotient lines of the free module of rank two. -/
noncomputable abbrev line : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  Module.Grassmannian.functor (R := k) (M := Fin 2 → k) 1 ⋙ uliftFunctor.{u + 1}

/-- The coordinates of the points `[1 : X]` and `[X : 1]`. -/
noncomputable def lineRow (i : ULift.{u + 1} (Fin 2)) : Fin 2 → k[X] :=
  ![![1, X], ![X, 1]] i.down

theorem lineRow_self (i : ULift.{u + 1} (Fin 2)) : lineRow k i i.down = 1 := by
  obtain ⟨i⟩ := i
  fin_cases i <;> rfl

/-- The two affine lines of the projective line, as points of it over `k[X]`. -/
noncomputable def linePoint (i : ULift.{u + 1} (Fin 2)) : (line k).Elements :=
  ⟨CommAlgCat.of k k[X], ⟨rowPoint (lineRow k i) (lineRow_self k i)⟩⟩

/-- As quotients of the free module of rank two they are given by the linear forms with these
coefficients. -/
theorem linePoint_eq_ker (i : ULift.{u + 1} (Fin 2)) :
    (linePoint k i).2.down.toSubmodule =
      LinearMap.ker ((Fintype.linearCombination k (lineRow k i)).liftBaseChange k[X]) :=
  rfl

/-- The rings of the points of the projective line. -/
noncomputable abbrev lineRings : nerve (line k).Elements ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (CategoryOfElements.π (line k))

/-- The affine lines as vertices of the nerve. -/
noncomputable abbrev lineAtlas (i : ULift.{u + 1} (Fin 2)) : (nerve (line k).Elements) _⦋0⦌ :=
  nerveEquiv.symm (linePoint k i)

/-- The sheaf `O(d)` on the projective line. -/
noncomputable def twist (d : ℤ) : ModuleDescentDatum (𝟙 _) (lineRings k) (lineAtlas k) :=
  rowTwist k (lineRow_self k) d

/-- The coordinate of an affine line, at a point of it. -/
noncomputable abbrev coordinate {i : ULift.{u + 1} (Fin 2)} {z : (nerve (line k).Elements) _⦋0⦌}
    (x : PointOver (lineAtlas k) i z) : pointRing (𝟙 _) (lineRings k) z :=
  projectionMap (𝟙 _) (lineRings k) (lineAtlas k) x (X : k[X])

/-- The generator of `O(d)` on an affine line, at a point of it. -/
noncomputable abbrev generator (d : ℤ) {i : ULift.{u + 1} (Fin 2)}
    {z : (nerve (line k).Elements) _⦋0⦌} (x : PointOver (lineAtlas k) i z) :
    (ModuleCat.extendScalars (projectionMap (𝟙 _) (lineRings k) (lineAtlas k) x)).obj
      ((twist k d).obj i) :=
  (1 : pointRing (𝟙 _) (lineRings k) z)
    ⊗ₜ[_,projectionMap (𝟙 _) (lineRings k) (lineAtlas k) x] (1 : k[X])

/-- On the overlap of the two affine lines it is glued by `t ^ (-d)`, for `t` the coordinate of the
first and the inverse of that of the second. -/
theorem twist_glue (d : ℤ) (w : (overlap (lineAtlas k) ⟨0⟩ ⟨1⟩ : SSet.{u + 1}) _⦋0⦌) :
    ∃ t : (pointRing (𝟙 _) (lineRings k) w.1.1)ˣ, coordinate k (overlap.fst w) = t ∧
      coordinate k (overlap.snd w) = (t⁻¹ : (pointRing (𝟙 _) (lineRings k) w.1.1)ˣ) ∧
        ((twist k d).glue ⟨0⟩ ⟨1⟩ w).hom (generator k d (overlap.fst w)) =
          ((t ^ (-d) : (pointRing (𝟙 _) (lineRings k) w.1.1)ˣ) :
            pointRing (𝟙 _) (lineRings k) w.1.1) • generator k d (overlap.snd w) :=
  ⟨rowFactor (h := lineRow_self k) (overlap.fst w) (overlap.snd w), rfl, rfl,
    rowTwist_glue (h := lineRow_self k) d w⟩

/-- The sections of `O(d)` are, on the first affine line, the polynomials of degree at most `d`. -/
theorem exists_section_twist_iff (d : ℤ) (p : k[X]) :
    (∃ f : twist k 0 ⟶ twist k d, f.hom ⟨0⟩ (1 : k[X]) = p) ↔ ∀ m ∈ p.support, (m : ℤ) ≤ d :=
  exists_section_iff (h := lineRow_self k) (i := ⟨0⟩) (j := ⟨1⟩) rfl rfl d p

/-- A section of `O(d)` is determined by its values on the first affine line. -/
theorem twist_hom_ext {d : ℤ} {f g : twist k 0 ⟶ twist k d}
    (h : f.hom ⟨0⟩ (1 : k[X]) = g.hom ⟨0⟩ (1 : k[X])) : f = g :=
  hom_ext_rowTwist (h := lineRow_self k) (i := ⟨0⟩) (j := ⟨1⟩) rfl rfl
    (fun ⟨i⟩ => by fin_cases i <;> simp) h

end ProjectiveLine

end DerivedGeometry.ModuleDescentSanity
