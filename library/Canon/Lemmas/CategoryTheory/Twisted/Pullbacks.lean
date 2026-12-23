/-
Pullbacks of differential graded symmetric monoidal categories.
-/
import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Canon.ChainFactorization.DGModule
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration

/-!
# Pullbacks of dg symmetric monoidal categories

The pullback of two monoidal functors with the same target consists of pairs of objects with
isomorphic images.  If both functors are quasi-isomorphisms and the second is onto on morphisms, the
projections of the pullback are quasi-isomorphisms.

## Main definitions

* `CategoryTheory.DGPullback`: the pullback.
* `CategoryTheory.DGPullback.fstFunctor`, `CategoryTheory.DGPullback.sndFunctor`: the projections.

## Main results

* `CategoryTheory.DGPullback.isHomologyIso_left`, `CategoryTheory.DGPullback.isHomologyIso_right`
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization DirectSum

/-- A submodule of a product that contains the homogeneous parts of its elements is graded. -/
theorem isInternal_comap_prod {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N)
    [Decomposition ℳ] [Decomposition 𝒩] {S : Submodule R (M × N)}
    (h : ∀ x ∈ S, ∀ n, ((decompose ℳ x.1 n : M), (decompose 𝒩 x.2 n : N)) ∈ S) :
    IsInternal fun n => ((ℳ n).prod (𝒩 n)).comap S.subtype := by
  classical
  let P (n : ℤ) := ((ℳ n).prod (𝒩 n)).comap S.subtype
  let c := DirectSum.coeAddMonoidHom P
  have key (y : ⨁ n, P n) (n : ℤ) : ((decompose ℳ (c y).1.1 n : M), (decompose 𝒩 (c y).1.2 n : N)) =
      (y n).1.1 := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of m x =>
      have hx : x.1.1.1 ∈ ℳ m := x.2.1
      have hx' : x.1.1.2 ∈ 𝒩 m := x.2.2
      rw [DirectSum.coeAddMonoidHom_of]
      obtain rfl | hn := eq_or_ne m n
      · rw [decompose_of_mem_same _ hx, decompose_of_mem_same _ hx', DirectSum.of_eq_same]
      · rw [decompose_of_mem_ne _ hx hn, decompose_of_mem_ne _ hx' hn,
          DirectSum.of_eq_of_ne _ _ _ hn.symm]
        rfl
    | add x y hx hy => simp [← Prod.mk_add_mk, hx, hy]
  refine ⟨fun y y' hy => DFinsupp.ext fun n => Subtype.ext (Subtype.ext ?_), fun x => ?_⟩
  · rw [← key, ← key]
    exact congrArg (fun z : S => ((decompose ℳ z.1.1 n : M), (decompose 𝒩 z.1.2 n : N))) hy
  · let y : ⨁ n, P n := DirectSum.mk _
      ((decompose ℳ x.1.1).support ∪ (decompose 𝒩 x.1.2).support) fun n =>
        ⟨⟨_, h x.1 x.2 n⟩, (decompose ℳ x.1.1 n).2, (decompose 𝒩 x.1.2 n).2⟩
    have hy (n : ℤ) : (y n).1.1 = ((decompose ℳ x.1.1 n : M), (decompose 𝒩 x.1.2 n : N)) := by
      by_cases hn : n ∈ (decompose ℳ x.1.1).support ∪ (decompose 𝒩 x.1.2).support
      · simp only [y, DirectSum.mk_apply_of_mem hn]
      · simp only [y, DirectSum.mk_apply_of_notMem hn]
        rw [Finset.notMem_union, DFinsupp.notMem_support_iff, DFinsupp.notMem_support_iff] at hn
        rw [hn.1, hn.2]
        rfl
    refine ⟨y, Subtype.ext (Prod.ext
      ((decompose ℳ).injective (DFinsupp.ext fun n => Subtype.ext ?_))
      ((decompose 𝒩).injective (DFinsupp.ext fun n => Subtype.ext ?_)))⟩
    · exact congrArg (·.1) ((key y n).trans (hy n))
    · exact congrArg (·.2) ((key y n).trans (hy n))

/-- The kernel of a quasi-isomorphism that is onto is acyclic. -/
theorem _root_.ChainFactorization.IsHomologyIso.exists_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {g : M →ₗ[R] N} (hg : IsHomologyIso dM dN g) (hs : Function.Surjective g)
    (hd : ∀ x, dM (dM x) = 0) {z : M} (hz : dM z = 0) (hgz : g z = 0) :
    ∃ x, g x = 0 ∧ dM x = z := by
  have comm (x) : g (dM x) = dN (g x) := LinearMap.congr_fun hg.1 x
  obtain ⟨x, rfl⟩ := hg.2.1 z hz (hgz ▸ zero_mem _)
  obtain ⟨y, hy, e, he⟩ := hg.2.2 (g x) (by rw [← comm, hgz])
  obtain ⟨e, rfl⟩ := hs e
  exact ⟨x - y - dM e, by rw [map_sub, map_sub, comm, he, sub_self], by
    rw [map_sub, map_sub, hy, hd, sub_zero, sub_zero]⟩

section

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {D : Type u₃} [Category.{v₃} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R D]

/-- The objects of the pullback of two functors: objects whose images are isomorphic, by a closed
isomorphism of degree `0`. -/
structure DGPullback (F : DGSymmetricMonoidalFunctor R A D)
    (G : DGSymmetricMonoidalFunctor R B D) where
  /-- The first object. -/
  fst : A
  /-- The second object. -/
  snd : B
  /-- The isomorphism of their images. -/
  hom : F.obj fst ⟶ G.obj snd
  hom_mem : closedDegZero D hom
  [isIso : IsIso hom]

namespace DGPullback

variable {F : DGSymmetricMonoidalFunctor R A D} {G : DGSymmetricMonoidalFunctor R B D}

open LeftModule (restrictScalarsMonoidalMap)

instance (X : DGPullback F G) : IsIso X.hom := X.isIso

/-- The pairs of morphisms with equal images. -/
def pairs (X Y : DGPullback F G) : Submodule R ((X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)) :=
  LinearMap.eqLocus
    (Linear.rightComp R _ Y.hom ∘ₗ restrictScalarsMonoidalMap F _ _ ∘ₗ LinearMap.fst R _ _)
    (Linear.leftComp R _ X.hom ∘ₗ restrictScalarsMonoidalMap G _ _ ∘ₗ LinearMap.snd R _ _)

instance : Category (DGPullback F G) where
  Hom X Y := pairs X Y
  id X := ⟨(𝟙 _, 𝟙 _), by
    show F.map (𝟙 X.fst) ≫ X.hom = X.hom ≫ G.map (𝟙 X.snd)
    rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]⟩
  comp {X Y Z} f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), by
    have hf : F.map f.1.1 ≫ Y.hom = X.hom ≫ G.map f.1.2 := f.2
    have hg : F.map g.1.1 ≫ Z.hom = Y.hom ≫ G.map g.1.2 := g.2
    show F.map (f.1.1 ≫ g.1.1) ≫ Z.hom = X.hom ≫ G.map (f.1.2 ≫ g.1.2)
    rw [F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]⟩
  id_comp _ := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id _ := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc _ _ _ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

instance : Preadditive (DGPullback F G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (pairs X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _))
  comp_add _ _ _ _ _ _ := Subtype.ext (Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _))

instance : Linear R (DGPullback F G) where
  homModule X Y := inferInstanceAs (Module R (pairs X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Prod.ext (Linear.smul_comp _ _ _ _ _ _)
    (Linear.smul_comp _ _ _ _ _ _))
  comp_smul _ _ _ _ _ _ := Subtype.ext (Prod.ext (Linear.comp_smul _ _ _ _ _ _)
    (Linear.comp_smul _ _ _ _ _ _))

variable (X Y : DGPullback F G)

/-- The first morphism of a pair. -/
def left : (X ⟶ Y) →ₗ[R] (X.fst ⟶ Y.fst) := LinearMap.fst R _ _ ∘ₗ (pairs X Y).subtype

/-- The second morphism of a pair. -/
def right : (X ⟶ Y) →ₗ[R] (X.snd ⟶ Y.snd) := LinearMap.snd R _ _ ∘ₗ (pairs X Y).subtype

variable {X Y}

theorem hom_ext {f g : X ⟶ Y} (h₁ : left X Y f = left X Y g) (h₂ : right X Y f = right X Y g) :
    f = g :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem w (f : X ⟶ Y) : F.map (left X Y f) ≫ Y.hom = X.hom ≫ G.map (right X Y f) := f.2

/-- The morphism given by two morphisms with equal images. -/
def homMk (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd)
    (h : F.map f ≫ Y.hom = X.hom ≫ G.map g) : X ⟶ Y :=
  ⟨(f, g), h⟩

theorem isInternal_degree : IsInternal fun n =>
    ((homDeg X.fst Y.fst n).prod (homDeg X.snd Y.snd n)).comap (pairs X Y).subtype :=
  isInternal_comap_prod _ _ fun x hx n => by
    have h : F.map x.1 ≫ Y.hom = X.hom ≫ G.map x.2 := hx
    have h₁ := decompose_map (ℳ := homDeg X.fst Y.fst) (𝒩 := homDeg (F.obj X.fst) (G.obj Y.snd))
      (Linear.rightComp R _ Y.hom ∘ₗ restrictScalarsMonoidalMap F _ _)
      (fun hx => comp_mem_of_right (F.map_mem hx) Y.hom_mem.1) x.1 n
    have h₂ := decompose_map (ℳ := homDeg X.snd Y.snd) (𝒩 := homDeg (F.obj X.fst) (G.obj Y.snd))
      (Linear.leftComp R _ X.hom ∘ₗ restrictScalarsMonoidalMap G _ _)
      (fun hx => comp_mem_of_left X.hom_mem.1 (G.map_mem hx)) x.2 n
    exact h₁.trans ((congrArg (fun y => (decompose (homDeg (F.obj X.fst) (G.obj Y.snd)) y n :
      F.obj X.fst ⟶ G.obj Y.snd)) h).trans h₂.symm)

instance : ChainDGCategory R (DGPullback F G) where
  homDeg X Y n := ((homDeg X.fst Y.fst n).prod (homDeg X.snd Y.snd n)).comap (pairs X Y).subtype
  decomposition X Y := isInternal_degree.chooseDecomposition
  d X Y := ((d X.fst Y.fst ∘ₗ left X Y).prod (d X.snd Y.snd ∘ₗ right X Y)).codRestrict
    (pairs X Y) fun f => by
      show F.map (d _ _ (left X Y f)) ≫ Y.hom = X.hom ≫ G.map (d _ _ (right X Y f))
      rw [F.map_d, G.map_d, ← d_comp_of_right _ Y.hom_mem, w, d_comp_of_left X.hom_mem]
  d_mem hf := ⟨d_mem hf.1, d_mem hf.2⟩
  d_d f := hom_ext (d_d (left _ _ f)) (d_d (right _ _ f))
  id_mem X := ⟨id_mem X.fst, id_mem X.snd⟩
  comp_mem hf hg := ⟨comp_mem hf.1 hg.1, comp_mem hf.2 hg.2⟩
  d_comp f _ hg := hom_ext (d_comp (left _ _ f) hg.1) (d_comp (right _ _ f) hg.2)

/-- The isomorphism given by isomorphisms with equal images. -/
def isoMk (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd)
    (h : F.map e.hom ≫ Y.hom = X.hom ≫ G.map e'.hom) : X ≅ Y where
  hom := homMk e.hom e'.hom h
  inv := homMk e.inv e'.inv (by
    have : IsIso (F.map e.hom) := inferInstanceAs (IsIso (F.toFunctor.map e.hom))
    rw [← cancel_epi (F.map e.hom), ← Category.assoc, ← F.map_comp, e.hom_inv_id, F.map_id,
      Category.id_comp, ← Category.assoc, h, Category.assoc, ← G.map_comp, e'.hom_inv_id, G.map_id,
      Category.comp_id])
  hom_inv_id := hom_ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id e'.inv_hom_id

/-- If the second functor is a quasi-isomorphism and onto on morphisms, the projection to the first
category is a quasi-isomorphism. -/
theorem isHomologyIso_left (hG : IsHomologyIso (d X.snd Y.snd) (d _ _)
    (restrictScalarsMonoidalMap G X.snd Y.snd))
    (hs : Function.Surjective (G.map : (X.snd ⟶ Y.snd) → _)) :
    IsHomologyIso (d X Y) (d X.fst Y.fst) (left X Y) := by
  have key (u : X.fst ⟶ Y.fst) : ∃ v : X.snd ⟶ Y.snd, F.map u ≫ Y.hom = X.hom ≫ G.map v :=
    (hs (inv X.hom ≫ F.map u ≫ Y.hom)).imp fun v hv => by rw [hv, IsIso.hom_inv_id_assoc]
  have hd {u : X.fst ⟶ Y.fst} {v : X.snd ⟶ Y.snd} (h : F.map u ≫ Y.hom = X.hom ≫ G.map v) :
      F.map (d _ _ u) ≫ Y.hom = X.hom ≫ G.map (d _ _ v) := by
    rw [F.map_d, G.map_d, ← d_comp_of_right _ Y.hom_mem, h, d_comp_of_left X.hom_mem]
  let g := restrictScalarsMonoidalMap G X.snd Y.snd
  refine ⟨rfl, fun x hx => ?_, fun z hz => ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := key u
    have h₁ : d _ _ (right X Y x) = 0 := congrArg (right X Y) hx
    obtain ⟨y, hy, hy'⟩ := hG.exists_of_surjective hs d_d (z := right X Y x - d _ _ v)
      (by rw [map_sub, h₁, d_d, sub_zero]) ((map_sub g _ _).trans (sub_eq_zero.2
        ((cancel_epi X.hom).1 ((w x).symm.trans (by rw [← hu, hd hv]; rfl)))))
    exact ⟨homMk u (v + y) (hv.trans (congrArg (X.hom ≫ ·) ((map_add g v y).trans
      (add_eq_left.2 hy)).symm)), hom_ext hu
        ((map_add (d _ _) v y).trans (by rw [hy', add_sub_cancel]))⟩
  · obtain ⟨v, hv⟩ := key z
    obtain ⟨y, hy, hy'⟩ := hG.exists_of_surjective hs d_d (d_d v)
      ((cancel_epi X.hom).1 ((hd hv).symm.trans (by
        rw [hz]
        exact (congrArg (· ≫ Y.hom) (map_zero (restrictScalarsMonoidalMap F _ _))).trans
          (Limits.zero_comp.trans Limits.comp_zero.symm))))
    exact ⟨homMk z (v - y) (hv.trans (congrArg (X.hom ≫ ·) ((map_sub g v y).trans
      (sub_eq_self.2 hy)).symm)), hom_ext hz ((map_sub (d _ _) v y).trans (sub_eq_zero.2 hy'.symm)),
        0, (map_zero _).trans (sub_self z).symm⟩

/-- If both functors are quasi-isomorphisms and the second is onto on morphisms, the projection to
the second category is a quasi-isomorphism. -/
theorem isHomologyIso_right (hF : IsHomologyIso (d X.fst Y.fst) (d _ _)
    (restrictScalarsMonoidalMap F X.fst Y.fst)) (hG : IsHomologyIso (d X.snd Y.snd) (d _ _)
    (restrictScalarsMonoidalMap G X.snd Y.snd))
    (hs : Function.Surjective (G.map : (X.snd ⟶ Y.snd) → _)) :
    IsHomologyIso (d X Y) (d X.snd Y.snd) (right X Y) := by
  let e : (F.obj X.fst ⟶ F.obj Y.fst) →ₗ[R] (G.obj X.snd ⟶ G.obj Y.snd) :=
    Linear.leftComp R _ (inv X.hom) ∘ₗ Linear.rightComp R _ Y.hom
  have he : IsHomologyIso (d _ _) (d _ _) e := by
    refine .of_bijective (LinearMap.ext fun f => ?_) ⟨fun f f' h => ?_, fun f => ?_⟩
    · exact (congrArg (inv X.hom ≫ ·) (d_comp_of_right f Y.hom_mem).symm).trans
        (d_comp_of_left (closedDegZero_inv _ X.hom_mem) _).symm
    · exact (cancel_mono Y.hom).1 ((cancel_epi (inv X.hom)).1 h)
    · refine ⟨X.hom ≫ f ≫ inv Y.hom, ?_⟩
      simp [e]
  refine IsHomologyIso.of_comp_left rfl hG ?_
  have h := ((isHomologyIso_left (F := F) hG hs).comp hF).comp he
  convert h using 1
  refine LinearMap.ext fun f => ?_
  exact ((IsIso.inv_comp_eq X.hom).2 (w f)).symm

section Monoidal

variable [hF : ∀ X Y, IsIso (F.μ X Y)]

variable (F G) in
/-- The union of two morphisms between images. -/
def unionHom {a a' : A} {b b' : B} (f : F.obj a ⟶ G.obj b) (f' : F.obj a' ⟶ G.obj b') :
    F.obj (tensorObj a a') ⟶ G.obj (tensorObj b b') :=
  inv (F.μ a a') ≫ tensorHom f f' ≫ G.μ b b'

variable {a a' a'' : A} {b b' b'' : B} {f : F.obj a ⟶ G.obj b} {f' : F.obj a' ⟶ G.obj b'}
  {f'' : F.obj a'' ⟶ G.obj b''}

theorem μ_unionHom : F.μ a a' ≫ unionHom F G f f' = tensorHom f f' ≫ G.μ b b' :=
  IsIso.hom_inv_id_assoc _ _

theorem unionHom_mem (hf : closedDegZero D f) (hf' : closedDegZero D f') :
    closedDegZero D (unionHom F G f f') :=
  (closedDegZero D).comp_mem _ _ (closedDegZero_inv _ (F.μ_mem _ _))
    ((closedDegZero D).comp_mem _ _ (closedDegZero_tensorHom hf hf') (G.μ_mem _ _))

theorem braiding_unionHom (hf : closedDegZero D f) (hf' : closedDegZero D f') :
    F.map (braiding a a').hom ≫ unionHom F G f' f =
      unionHom F G f f' ≫ G.map (braiding b b').hom := by
  rw [← cancel_epi (F.μ a a'), ← Category.assoc, ← F.symmetry, Category.assoc, μ_unionHom,
    ← Category.assoc, ← tensorHom_comp_braiding hf hf', Category.assoc, G.symmetry,
    ← Category.assoc, ← μ_unionHom, Category.assoc]

theorem map_tensorHom_unionHom {a₁ a₁' : A} {b₁ b₁' : B} {g : F.obj a₁ ⟶ G.obj b₁}
    {g' : F.obj a₁' ⟶ G.obj b₁'} (hf : closedDegZero D f) (hg' : closedDegZero D g') {x : a ⟶ a₁}
    {x' : a' ⟶ a₁'} {y : b ⟶ b₁} {y' : b' ⟶ b₁'} (h : F.map x ≫ g = f ≫ G.map y)
    (h' : F.map x' ≫ g' = f' ≫ G.map y') :
    F.map (tensorHom x x') ≫ unionHom F G g g' = unionHom F G f f' ≫ G.map (tensorHom y y') := by
  rw [← cancel_epi (F.μ a a'), ← Category.assoc, ← F.μ_natural, Category.assoc, μ_unionHom,
    ← Category.assoc, tensorHom_comp_of_right _ _ _ hg'.1, h, h',
    ← tensorHom_comp_of_left _ _ _ hf.1, Category.assoc, G.μ_natural, ← Category.assoc,
    ← μ_unionHom, Category.assoc]

theorem associator_unionHom (hf : closedDegZero D f) :
    F.map (associator a a' a'').hom ≫ unionHom F G f (unionHom F G f' f'') =
      unionHom F G (unionHom F G f f') f'' ≫ G.map (associator b b' b'').hom := by
  have h₁ : tensorHom (F.μ a a') (𝟙 (F.obj a'')) ≫ F.μ _ _ ≫ unionHom F G (unionHom F G f f') f'' =
      tensorHom (tensorHom f f') f'' ≫ tensorHom (G.μ b b') (𝟙 _) ≫ G.μ _ _ := by
    rw [μ_unionHom, ← Category.assoc, tensorHom_comp_of_left _ _ _ (F.μ_mem a a').1, μ_unionHom,
      ← Category.assoc, tensorHom_comp_of_right _ _ _ (id_mem _), Category.id_comp,
      Category.comp_id]
  have h₂ : tensorHom (𝟙 (F.obj a)) (F.μ a' a'') ≫ F.μ _ _ ≫
      unionHom F G f (unionHom F G f' f'') =
      tensorHom f (tensorHom f' f'') ≫ tensorHom (𝟙 _) (G.μ b' b'') ≫ G.μ _ _ := by
    rw [μ_unionHom, ← Category.assoc, tensorHom_comp_of_left _ _ _ (id_mem _), μ_unionHom,
      ← Category.assoc, tensorHom_comp_of_left _ _ _ hf.1, Category.id_comp, Category.comp_id]
  have := isIso_tensorHom (F.μ_mem a a') ((closedDegZero D).id_mem (F.obj a''))
  rw [← cancel_epi (tensorHom (F.μ a a') (𝟙 (F.obj a'')) ≫ F.μ (tensorObj a a') a'')]
  calc
    _ = (associator _ _ _).hom ≫ tensorHom (𝟙 (F.obj a)) (F.μ a' a'') ≫ F.μ _ _ ≫
        unionHom F G f (unionHom F G f' f'') := by
      simp only [Category.assoc]
      rw [← Category.assoc (F.μ _ _), ← Category.assoc (tensorHom _ _), F.associativity]
      simp only [Category.assoc]
    _ = tensorHom (tensorHom f f') f'' ≫ (associator _ _ _).hom ≫ tensorHom (𝟙 _) (G.μ b' b'') ≫
        G.μ _ _ := by
      rw [h₂, ← Category.assoc, ← associator_naturality, Category.assoc]
    _ = _ := by
      rw [← G.associativity]
      simpa only [Category.assoc] using
        (congrArg (· ≫ G.map (associator b b' b'').hom) h₁).symm

variable [hG : ∀ X Y, IsIso (G.μ X Y)]

theorem isIso_unionHom [IsIso f] [IsIso f'] (hf : closedDegZero D f) (hf' : closedDegZero D f') :
    IsIso (unionHom F G f f') := by
  have := isIso_tensorHom hf hf'
  unfold unionHom
  infer_instance

/-- The union of two objects. -/
@[simps]
def union (X Y : DGPullback F G) : DGPullback F G where
  fst := tensorObj X.fst Y.fst
  snd := tensorObj X.snd Y.snd
  hom := unionHom F G X.hom Y.hom
  hom_mem := unionHom_mem X.hom_mem Y.hom_mem
  isIso := isIso_unionHom X.hom_mem Y.hom_mem

instance : DGSymmetricMonoidalCategory R (DGPullback F G) where
  tensorObj := union
  tensorHom {X X' Y Y'} := LinearMap.mk₂ R
    (fun f g => homMk (X := union X Y) (Y := union X' Y') (tensorHom (left X X' f) (left Y Y' g))
      (tensorHom (right X X' f) (right Y Y' g))
      (map_tensorHom_unionHom X.hom_mem Y'.hom_mem (w f) (w g)))
    (fun _ _ _ => hom_ext (LinearMap.map_add₂ tensorHom _ _ _) (LinearMap.map_add₂ tensorHom _ _ _))
    (fun _ _ _ => hom_ext (LinearMap.map_smul₂ tensorHom _ _ _)
      (LinearMap.map_smul₂ tensorHom _ _ _))
    (fun _ _ _ => hom_ext (map_add (tensorHom _) _ _) (map_add (tensorHom _) _ _))
    (fun _ _ _ => hom_ext (map_smul (tensorHom _) _ _) (map_smul (tensorHom _) _ _))
  tensorHom_mem hf hg := ⟨tensorHom_mem hf.1 hg.1, tensorHom_mem hf.2 hg.2⟩
  d_tensorHom _ hf := hom_ext (d_tensorHom _ hf.1) (d_tensorHom _ hf.2)
  tensorHom_id _ _ := hom_ext (tensorHom_id _ _) (tensorHom_id _ _)
  tensorHom_comp _ _ _ hf hg' := hom_ext (tensorHom_comp _ _ hf.1 hg'.1)
    (tensorHom_comp _ _ hf.2 hg'.2)
  associator X _ _ := isoMk (associator _ _ _) (associator _ _ _)
    (associator_unionHom X.hom_mem)
  associator_mem _ _ _ := ⟨⟨(associator_mem _ _ _).1, (associator_mem _ _ _).1⟩,
    hom_ext (associator_mem _ _ _).2 (associator_mem _ _ _).2⟩
  associator_naturality _ _ _ := hom_ext (associator_naturality _ _ _) (associator_naturality _ _ _)
  braiding X Y := isoMk (braiding _ _) (braiding _ _) (braiding_unionHom X.hom_mem Y.hom_mem)
  braiding_mem _ _ := ⟨⟨(braiding_mem _ _).1, (braiding_mem _ _).1⟩,
    hom_ext (braiding_mem _ _).2 (braiding_mem _ _).2⟩
  braiding_naturality hf hg := hom_ext (braiding_naturality hf.1 hg.1)
    (braiding_naturality hf.2 hg.2)
  pentagon _ _ _ _ := hom_ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  hexagon _ _ _ := hom_ext (hexagon _ _ _) (hexagon _ _ _)
  symmetry _ _ := hom_ext (symmetry _ _) (symmetry _ _)

/-- A union of two objects is isomorphic to an object if its parts are, compatibly. -/
def unionIso {X Y Z : DGPullback F G} (e : tensorObj X.fst Y.fst ≅ Z.fst)
    (e' : tensorObj X.snd Y.snd ≅ Z.snd) (h : F.μ X.fst Y.fst ≫ F.map e.hom ≫ Z.hom =
      tensorHom X.hom Y.hom ≫ G.μ X.snd Y.snd ≫ G.map e'.hom) : tensorObj X Y ≅ Z :=
  isoMk e e' ((cancel_epi (F.μ X.fst Y.fst)).1 (h.trans (by
    rw [← Category.assoc, ← μ_unionHom, Category.assoc]
    rfl)))

theorem closedDegZero_unionIso {X Y Z : DGPullback F G} {e : tensorObj X.fst Y.fst ≅ Z.fst}
    {e' : tensorObj X.snd Y.snd ≅ Z.snd} {h : F.μ X.fst Y.fst ≫ F.map e.hom ≫ Z.hom =
      tensorHom X.hom Y.hom ≫ G.μ X.snd Y.snd ≫ G.map e'.hom} (he : closedDegZero A e.hom)
    (he' : closedDegZero B e'.hom) : closedDegZero (DGPullback F G) (unionIso e e' h).hom :=
  ⟨⟨he.1, he'.1⟩, hom_ext he.2 he'.2⟩

variable (F G) in
/-- The first object, as a monoidal functor with identity comparison maps. -/
@[simps obj μ]
def fstFunctor : DGSymmetricMonoidalFunctor R (DGPullback F G) A where
  obj X := X.fst
  map f := left _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf.1
  map_d _ := rfl
  μ _ _ := 𝟙 _
  μ_mem _ _ := (closedDegZero A).id_mem _
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := id_associativity X.fst Y.fst Z.fst
  symmetry _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable (F G) in
/-- The second object, as a monoidal functor with identity comparison maps. -/
@[simps obj μ]
def sndFunctor : DGSymmetricMonoidalFunctor R (DGPullback F G) B where
  obj X := X.snd
  map f := right _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf.2
  map_d _ := rfl
  μ _ _ := 𝟙 _
  μ_mem _ _ := (closedDegZero B).id_mem _
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := id_associativity X.snd Y.snd Z.snd
  symmetry _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

instance isIso_μ_fstFunctor (X Y : DGPullback F G) : IsIso ((fstFunctor F G).μ X Y) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj X.fst Y.fst)))

instance isIso_μ_sndFunctor (X Y : DGPullback F G) : IsIso ((sndFunctor F G).μ X Y) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj X.snd Y.snd)))

end Monoidal

end DGPullback

end

end CategoryTheory
