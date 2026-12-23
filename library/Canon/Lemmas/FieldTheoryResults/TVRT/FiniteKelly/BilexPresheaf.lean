/-
Presheaves on a product that are linear and left exact in each variable.
-/
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# Presheaves that are linear and left exact in each of two variables

For small linear categories `A` and `B`, a presheaf of vector spaces on `A × B` is bi-left-exact
when it is linear in each variable and turns cokernels in either variable into kernels. These
presheaves form a reflective subcategory of all presheaves, so they have all small colimits.
The reflection of the free presheaf on a pair is the value there of the tensor product of `A`
and `B`.

* `FieldTheoryResults.TVRT.IsBilex`: the condition.
* `FieldTheoryResults.TVRT.free`, `FieldTheoryResults.TVRT.elemEquiv`: the free presheaf on a pair.
* `FieldTheoryResults.TVRT.isBilex_iff_isLocal`: the condition is orthogonality to a small family of maps.
* `FieldTheoryResults.TVRT.bilex_isRightAdjoint`: the subcategory is reflective.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace FieldTheoryResults.TVRT

variable (k : Type u) [Field k] (A B : Type u) [SmallCategory A] [SmallCategory B]

/-- A presheaf of vector spaces on a product. -/
abbrev PairPresheaf : Type (u + 1) :=
  (A × B)ᵒᵖ ⥤ ModuleCat.{u} k

variable {k A B}

/-- The free presheaf on a pair of objects. -/
def free (p : A × B) : PairPresheaf k A B :=
  Presheaf.freeYoneda p (ModuleCat.of k k)

/-- Maps out of the free presheaf on a pair are elements at that pair. -/
def elemEquiv {p : A × B} {H : PairPresheaf k A B} : (free p ⟶ H) ≃ H.obj (op p) :=
  Presheaf.freeYonedaHomEquiv.trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf k k _).toEquiv)

/-- Elements are natural in the presheaf. -/
theorem elemEquiv_comp {p : A × B} {H H' : PairPresheaf k A B} (x : free p ⟶ H) (f : H ⟶ H') :
    elemEquiv (x ≫ f) = f.app (op p) (elemEquiv x) := by
  have h := Presheaf.freeYonedaHomEquiv_comp x f
  exact congrArg (fun t : ModuleCat.of k k ⟶ H'.obj (op p) => t (1 : k)) h

/-- The map of free presheaves given by a morphism of pairs. -/
def freeMap {p q : A × B} (g : p ⟶ q) : (free p : PairPresheaf k A B) ⟶ free q :=
  elemEquiv.symm ((free q).map g.op (elemEquiv (𝟙 (free q))))

/-- Precomposition with a map of free presheaves restricts elements. -/
theorem elemEquiv_freeMap_comp {p q : A × B} (g : p ⟶ q) {H : PairPresheaf k A B}
    (x : free q ⟶ H) : elemEquiv (freeMap g ≫ x) = H.map g.op (elemEquiv x) := by
  rw [elemEquiv_comp, freeMap, Equiv.apply_symm_apply, NatTrans.naturality_apply,
    ← elemEquiv_comp, Category.id_comp]

/-- Elements add. -/
theorem elemEquiv_add {p : A × B} {H : PairPresheaf k A B} (x y : free p ⟶ H) :
    elemEquiv (x + y) = elemEquiv x + elemEquiv y := by
  rw [← Category.id_comp (x + y), elemEquiv_comp]
  rw [← Category.id_comp x, ← Category.id_comp y, elemEquiv_comp, elemEquiv_comp]
  simp

/-- Elements scale. -/
theorem elemEquiv_smul {p : A × B} {H : PairPresheaf k A B} (r : k) (x : free p ⟶ H) :
    elemEquiv (r • x) = r • elemEquiv x := by
  rw [← Category.id_comp (r • x), elemEquiv_comp]
  rw [← Category.id_comp x, elemEquiv_comp]
  simp

/-- The zero map has the zero element. -/
theorem elemEquiv_zero {p : A × B} {H : PairPresheaf k A B} :
    elemEquiv (0 : free p ⟶ H) = 0 := by
  have h := elemEquiv_add (0 : free p ⟶ H) 0
  simpa using h

/-- Elements subtract. -/
theorem elemEquiv_sub {p : A × B} {H : PairPresheaf k A B} (x y : free p ⟶ H) :
    elemEquiv (x - y) = elemEquiv x - elemEquiv y := by
  rw [eq_sub_iff_add_eq, ← elemEquiv_add, sub_add_cancel]

/-- The element of a defect of additivity. -/
theorem elemEquiv_additivity_comp {p q : A × B} (g g₁ g₂ : p ⟶ q) {H : PairPresheaf k A B}
    (x : H.obj (op q)) :
    elemEquiv ((freeMap g - (freeMap g₁ + freeMap g₂)) ≫ elemEquiv.symm x) =
      H.map g.op x - (H.map g₁.op x + H.map g₂.op x) := by
  simp only [Preadditive.sub_comp, Preadditive.add_comp, elemEquiv_sub, elemEquiv_add,
    elemEquiv_freeMap_comp, Equiv.apply_symm_apply]

/-- The element of a defect of homogeneity. -/
theorem elemEquiv_homogeneity_comp {p q : A × B} (r : k) (g g₁ : p ⟶ q) {H : PairPresheaf k A B}
    (x : H.obj (op q)) :
    elemEquiv ((freeMap g - r • freeMap g₁) ≫ elemEquiv.symm x) =
      H.map g.op x - r • H.map g₁.op x := by
  simp only [Preadditive.sub_comp, Linear.smul_comp, elemEquiv_sub, elemEquiv_smul,
    elemEquiv_freeMap_comp, Equiv.apply_symm_apply]

/-- A morphism of the first variable, at an object of the second. -/
abbrev fstHom {a a' : A} (f : a ⟶ a') (b : B) : (a, b) ⟶ (a', b) :=
  (f, 𝟙 b)

/-- A morphism of the second variable, at an object of the first. -/
abbrev sndHom (a : A) {b b' : B} (f : b ⟶ b') : (a, b) ⟶ (a, b') :=
  (𝟙 a, f)

section Linear

variable [Preadditive A] [Linear k A] [HasFiniteColimits A]
  [Preadditive B] [Linear k B] [HasFiniteColimits B]

/-- A presheaf on `A × B` that is linear in each variable and turns cokernels in either variable
into kernels. -/
structure IsBilex (H : PairPresheaf k A B) : Prop where
  /-- Additive in the first variable. -/
  add_fst {a a' : A} (f g : a ⟶ a') (b : B) (x : H.obj (op (a', b))) :
    H.map (fstHom (f + g) b).op x =
      H.map (fstHom (f) b).op x + H.map (fstHom (g) b).op x
  /-- Additive in the second variable. -/
  add_snd (a : A) {b b' : B} (f g : b ⟶ b') (x : H.obj (op (a, b'))) :
    H.map (sndHom a (f + g)).op x =
      H.map (sndHom a (f)).op x + H.map (sndHom a (g)).op x
  /-- Homogeneous in the first variable. -/
  smul_fst (r : k) {a a' : A} (f : a ⟶ a') (b : B) (x : H.obj (op (a', b))) :
    H.map (fstHom (r • f) b).op x =
      r • H.map (fstHom (f) b).op x
  /-- Homogeneous in the second variable. -/
  smul_snd (r : k) (a : A) {b b' : B} (f : b ⟶ b') (x : H.obj (op (a, b'))) :
    H.map (sndHom a (r • f)).op x =
      r • H.map (sndHom a (f)).op x
  /-- An element that a morphism of the first variable kills comes uniquely from the cokernel. -/
  coker_fst {a a' : A} (f : a ⟶ a') (b : B) (x : H.obj (op (a', b))) :
    H.map (fstHom (f) b).op x = 0 →
      ∃! y, H.map (fstHom (cokernel.π f) b).op y = x
  /-- An element that a morphism of the second variable kills comes uniquely from the cokernel. -/
  coker_snd (a : A) {b b' : B} (f : b ⟶ b') (x : H.obj (op (a, b'))) :
    H.map (sndHom a (f)).op x = 0 →
      ∃! y, H.map (sndHom a (cokernel.π f)).op y = x

variable (k A B)

/-- The bi-left-exact presheaves, as a property of presheaves. -/
def bilex : ObjectProperty (PairPresheaf k A B) :=
  IsBilex

/-- The relations of linearity: pairs with two or three parallel morphisms. -/
inductive RelationIndex : Type u
  /-- Additivity in the first variable. -/
  | addFst {a a' : A} (f g : a ⟶ a') (b : B)
  /-- Additivity in the second variable. -/
  | addSnd (a : A) {b b' : B} (f g : b ⟶ b')
  /-- Homogeneity in the first variable. -/
  | smulFst (r : k) {a a' : A} (f : a ⟶ a') (b : B)
  /-- Homogeneity in the second variable. -/
  | smulSnd (r : k) (a : A) {b b' : B} (f : b ⟶ b')

variable {k A B}

/-- The source of a relation. -/
def RelationIndex.src : RelationIndex k A B → A × B
  | .addFst (a := a) _ _ b => (a, b)
  | .addSnd a (b := b) _ _ => (a, b)
  | .smulFst _ (a := a) _ b => (a, b)
  | .smulSnd _ a (b := b) _ => (a, b)

/-- The target of a relation. -/
def RelationIndex.tgt : RelationIndex k A B → A × B
  | .addFst (a' := a') _ _ b => (a', b)
  | .addSnd a (b' := b') _ _ => (a, b')
  | .smulFst _ (a' := a') _ b => (a', b)
  | .smulSnd _ a (b' := b') _ => (a, b')

/-- The map of free presheaves that a relation asks to vanish. -/
def RelationIndex.defect : (i : RelationIndex k A B) →
    ((free i.src : PairPresheaf k A B) ⟶ free i.tgt)
  | .addFst f g b =>
    freeMap (fstHom (f + g) b) -
      (freeMap (fstHom (f) b) + freeMap (fstHom (g) b))
  | .addSnd a f g =>
    freeMap (sndHom a (f + g)) -
      (freeMap (sndHom a (f)) + freeMap (sndHom a (g)))
  | .smulFst r f b =>
    freeMap (fstHom (r • f) b) - r • freeMap (fstHom (f) b)
  | .smulSnd r a f =>
    freeMap (sndHom a (r • f)) - r • freeMap (sndHom a (f))

variable (A B) in
/-- A morphism of one variable, at an object of the other. -/
inductive CokernelIndex : Type u
  /-- In the first variable. -/
  | fst {a a' : A} (f : a ⟶ a') (b : B)
  /-- In the second variable. -/
  | snd (a : A) {b b' : B} (f : b ⟶ b')

/-- The three pairs of a cokernel index. -/
def CokernelIndex.obj : CokernelIndex A B → Fin 3 → A × B
  | .fst (a := a) (a' := a') f b => ![(a, b), (a', b), (cokernel f, b)]
  | .snd a (b := b) (b' := b') f => ![(a, b), (a, b'), (a, cokernel f)]

/-- The morphism of a cokernel index. -/
def CokernelIndex.hom : (i : CokernelIndex A B) → (i.obj 0 ⟶ i.obj 1)
  | .fst f b => fstHom f b
  | .snd a f => sndHom a f

/-- The cokernel projection of a cokernel index. -/
def CokernelIndex.proj : (i : CokernelIndex A B) → (i.obj 1 ⟶ i.obj 2)
  | .fst f b => fstHom (cokernel.π f) b
  | .snd a f => sndHom a (cokernel.π f)

omit [Linear k A] [Linear k B] in
/-- The free maps of a morphism and of its cokernel projection compose. -/
theorem CokernelIndex.w (i : CokernelIndex A B) :
    (freeMap i.hom : (free (i.obj 0) : PairPresheaf k A B) ⟶ _) ≫ freeMap i.proj =
      𝟙 _ ≫ freeMap (i.hom ≫ i.proj) := by
  rw [Category.id_comp]
  apply elemEquiv.injective
  conv_rhs => rw [← Category.comp_id (freeMap (i.hom ≫ i.proj))]
  rw [elemEquiv_freeMap_comp, elemEquiv_freeMap_comp]
  conv_lhs => rw [← Category.comp_id (freeMap i.proj), elemEquiv_freeMap_comp]
  rw [op_comp, Functor.map_comp]
  rfl

/-- The comparison that makes elements killed by a morphism come from its cokernel. -/
def CokernelIndex.comparison (i : CokernelIndex A B) :
    cokernel (freeMap i.hom : (free (i.obj 0) : PairPresheaf k A B) ⟶ _) ⟶
      cokernel (freeMap (i.hom ≫ i.proj) : (free (i.obj 0) : PairPresheaf k A B) ⟶ _) :=
  cokernel.map _ _ (𝟙 _) (freeMap i.proj) i.w

/-- A morphism followed by its cokernel projection is zero in the first variable. -/
theorem CokernelIndex.fst_hom_proj {a a' : A} (f : a ⟶ a') (b : B) :
    (CokernelIndex.fst f b).hom ≫ (CokernelIndex.fst f b).proj =
      fstHom (0 : a ⟶ cokernel f) b :=
  Prod.ext (cokernel.condition f) (Category.comp_id _)

/-- A morphism followed by its cokernel projection is zero in the second variable. -/
theorem CokernelIndex.snd_hom_proj (a : A) {b b' : B} (f : b ⟶ b') :
    (CokernelIndex.snd a f).hom ≫ (CokernelIndex.snd a f).proj =
      sndHom a (0 : b ⟶ cokernel f) :=
  Prod.ext (Category.comp_id _) (cokernel.condition f)

variable (k A B)

/-- The maps to which bi-left-exact presheaves are orthogonal. -/
def bilexMaps : MorphismProperty (PairPresheaf k A B) :=
  MorphismProperty.ofHoms (fun i : RelationIndex k A B => cokernel.π i.defect) ⊔
    MorphismProperty.ofHoms (fun i : CokernelIndex A B => i.comparison (k := k))

variable {k A B}

omit [Preadditive A] [Linear k A] [HasFiniteColimits A] [Preadditive B] [Linear k B]
  [HasFiniteColimits B] in
/-- Orthogonality to a quotient map is vanishing on what is divided out. -/
theorem bijective_cokernel_π_comp_iff {p q : PairPresheaf k A B} (d : p ⟶ q)
    (H : PairPresheaf k A B) :
    Function.Bijective (fun g : cokernel d ⟶ H => cokernel.π d ≫ g) ↔
      ∀ x : q ⟶ H, d ≫ x = 0 := by
  refine ⟨fun h x => ?_, fun h => ⟨fun g g' hg => (cancel_epi (cokernel.π d)).1 hg,
    fun x => ⟨cokernel.desc d x (h x), cokernel.π_desc _ _ _⟩⟩⟩
  obtain ⟨g, rfl⟩ := h.2 x
  rw [cokernel.condition_assoc, zero_comp]

omit [Preadditive A] [Linear k A] [HasFiniteColimits A] [Preadditive B] [Linear k B]
  [HasFiniteColimits B] in
/-- Orthogonality to a comparison of cokernels, in elements. -/
theorem bijective_cokernel_map_comp_iff {p₀ p₁ p₂ : A × B} (f : p₀ ⟶ p₁) (g : p₁ ⟶ p₂)
    (w : (freeMap f : (free p₀ : PairPresheaf k A B) ⟶ _) ≫ freeMap g = 𝟙 _ ≫ freeMap (f ≫ g))
    (H : PairPresheaf k A B) (hz : ∀ y : H.obj (op p₂), H.map (f ≫ g).op y = 0) :
    Function.Bijective (fun h => cokernel.map _ _ (𝟙 _) (freeMap g) w ≫ h :
        (cokernel (freeMap (f ≫ g)) ⟶ H) → _) ↔
      ∀ x : H.obj (op p₁), H.map f.op x = 0 → ∃! y, H.map g.op y = x := by
  have hd : ∀ y : free p₂ ⟶ H, freeMap (f ≫ g) ≫ y = 0 := fun y => elemEquiv.injective <| by
    rw [elemEquiv_freeMap_comp, hz, elemEquiv_zero]
  have hk : ∀ x : free p₁ ⟶ H, freeMap f ≫ x = 0 ↔ H.map f.op (elemEquiv x) = 0 := fun x => by
    rw [← elemEquiv.injective.eq_iff, elemEquiv_freeMap_comp, elemEquiv_zero]
  have hg : ∀ t : cokernel (freeMap (f ≫ g)) ⟶ H,
      elemEquiv (cokernel.π (freeMap f) ≫ cokernel.map _ _ (𝟙 _) (freeMap g) w ≫ t) =
        H.map g.op (elemEquiv (cokernel.π (freeMap (f ≫ g)) ≫ t)) := fun t => by
    rw [cokernel.π_desc_assoc, Category.assoc, elemEquiv_freeMap_comp]
  constructor
  · intro h x hx
    obtain ⟨x, rfl⟩ := elemEquiv.surjective x
    obtain ⟨t, ht⟩ := h.2 (cokernel.desc _ x ((hk x).2 hx))
    refine ⟨elemEquiv (cokernel.π _ ≫ t), ?_, ?_⟩
    · exact (hg t).symm.trans (congrArg elemEquiv
        ((congrArg (cokernel.π (freeMap f) ≫ ·) ht).trans (cokernel.π_desc _ _ _)))
    · intro y hy
      obtain ⟨y, rfl⟩ := elemEquiv.surjective y
      have : cokernel.desc _ y (hd y) = t := h.1 <| (cancel_epi (cokernel.π (freeMap f))).1 <| by
        apply elemEquiv.injective
        dsimp only
        rw [hg, cokernel.π_desc, hy]
        exact congrArg elemEquiv
          ((congrArg (cokernel.π (freeMap f) ≫ ·) ht).trans (cokernel.π_desc _ _ _)).symm
      rw [← this, cokernel.π_desc]
  · intro h
    refine ⟨fun s t hst => (cancel_epi (cokernel.π (freeMap (f ≫ g)))).1 ?_, fun x => ?_⟩
    · apply elemEquiv.injective
      obtain ⟨y, -, hu⟩ := h (H.map g.op (elemEquiv (cokernel.π _ ≫ t))) (by
        rw [← Functor.map_comp_apply, ← op_comp, hz])
      refine (hu _ ?_).trans (hu _ rfl).symm
      exact (hg s).symm.trans
        ((congrArg (fun e => elemEquiv (cokernel.π (freeMap f) ≫ e)) hst).trans (hg t))
    · obtain ⟨y, hy, -⟩ := h _ ((hk (cokernel.π _ ≫ x)).1 (by simp))
      refine ⟨cokernel.desc _ (elemEquiv.symm y) (hd _),
        (cancel_epi (cokernel.π (freeMap f))).1 (elemEquiv.injective ?_)⟩
      dsimp only
      rw [hg, cokernel.π_desc, Equiv.apply_symm_apply, hy]

/-- Being bi-left-exact is orthogonality to the family of maps. -/
theorem isBilex_iff_isLocal (H : PairPresheaf k A B) :
    IsBilex H ↔ (bilexMaps k A B).isLocal H := by
  have e : ∀ (i : RelationIndex k A B),
      Function.Bijective (fun g : cokernel i.defect ⟶ H => cokernel.π i.defect ≫ g) ↔
        ∀ x : H.obj (op i.tgt), elemEquiv (i.defect ≫ elemEquiv.symm x) = 0 := fun i => by
    rw [bijective_cokernel_π_comp_iff]
    refine ⟨fun h x => by rw [h, elemEquiv_zero], fun h x => elemEquiv.injective ?_⟩
    rw [← elemEquiv.symm_apply_apply x, h, elemEquiv_zero]
  constructor
  · intro h X Y m hm
    rcases hm with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · refine (e i).2 fun x => ?_
      cases i with
      | addFst f g b =>
        exact (elemEquiv_additivity_comp _ _ _ x).trans
          (sub_eq_zero.2 (h.add_fst f g b x))
      | addSnd a f g =>
        exact (elemEquiv_additivity_comp _ _ _ x).trans
          (sub_eq_zero.2 (h.add_snd a f g x))
      | smulFst r f b =>
        exact (elemEquiv_homogeneity_comp r _ _ x).trans
          (sub_eq_zero.2 (h.smul_fst r f b x))
      | smulSnd r a f =>
        exact (elemEquiv_homogeneity_comp r _ _ x).trans
          (sub_eq_zero.2 (h.smul_snd r a f x))
    · cases i with
      | @fst a a' f b =>
        refine (bijective_cokernel_map_comp_iff _ _ (CokernelIndex.w _) H
          fun y => ?_).2 fun x hx => h.coker_fst f b x hx
        rw [CokernelIndex.fst_hom_proj]
        have e : H.map (fstHom (0 : a ⟶ cokernel f) b).op y = 0 := by
          simpa using h.smul_fst (0 : k) (0 : _ ⟶ cokernel f) b y
        exact e
      | @snd a b b' f =>
        refine (bijective_cokernel_map_comp_iff _ _ (CokernelIndex.w _) H
          fun y => ?_).2 fun x hx => h.coker_snd a f x hx
        rw [CokernelIndex.snd_hom_proj]
        have e : H.map (sndHom a (0 : b ⟶ cokernel f)).op y = 0 := by
          simpa using h.smul_snd (0 : k) a (0 : _ ⟶ cokernel f) y
        exact e
  · intro h
    have r := fun i => (e i).1 (h _ (Or.inl ⟨i⟩))
    have hsf : ∀ (s : k) {a a' : A} (f : a ⟶ a') (b : B) (x : H.obj (op (a', b))),
        H.map (fstHom (s • f) b).op x =
          s • H.map (fstHom (f) b).op x := fun s _ _ f b x => by
      exact sub_eq_zero.1 ((elemEquiv_homogeneity_comp _ _ _ x).symm.trans (r (.smulFst s f b) x))
    have hss : ∀ (s : k) (a : A) {b b' : B} (f : b ⟶ b') (x : H.obj (op (a, b'))),
        H.map (sndHom a (s • f)).op x =
          s • H.map (sndHom a (f)).op x := fun s a _ _ f x => by
      exact sub_eq_zero.1 ((elemEquiv_homogeneity_comp _ _ _ x).symm.trans (r (.smulSnd s a f) x))
    exact
      { add_fst := fun f g b x => by
          exact sub_eq_zero.1 ((elemEquiv_additivity_comp _ _ _ x).symm.trans
            (r (.addFst f g b) x))
        add_snd := fun a _ _ f g x => by
          exact sub_eq_zero.1 ((elemEquiv_additivity_comp _ _ _ x).symm.trans
            (r (.addSnd a f g) x))
        smul_fst := hsf
        smul_snd := hss
        coker_fst := fun {a _} f b x hx =>
          (bijective_cokernel_map_comp_iff _ _ (CokernelIndex.w _) H fun y => by
            rw [CokernelIndex.fst_hom_proj]
            have e : H.map (fstHom (0 : a ⟶ cokernel f) b).op y = 0 := by
              simpa using hsf (0 : k) (0 : _ ⟶ cokernel f) b y
            exact e).1
            (h _ (Or.inr ⟨CokernelIndex.fst f b⟩)) x hx
        coker_snd := fun a {b _} f x hx =>
          (bijective_cokernel_map_comp_iff _ _ (CokernelIndex.w _) H fun y => by
            rw [CokernelIndex.snd_hom_proj]
            have e : H.map (sndHom a (0 : b ⟶ cokernel f)).op y = 0 := by
              simpa using hss (0 : k) a (0 : _ ⟶ cokernel f) y
            exact e).1
            (h _ (Or.inr ⟨CokernelIndex.snd a f⟩)) x hx }

omit [Preadditive A] [Linear k A] [HasFiniteColimits A] [Preadditive B] [Linear k B]
  [HasFiniteColimits B] in
/-- A free presheaf is finitely presentable. -/
theorem isFinitelyPresentable_free (p : A × B) :
    IsFinitelyPresentable.{u} (free p : PairPresheaf k A B) := by
  have : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
    rw [isFinitelyPresentable_iff_preservesFilteredColimits]
    refine ⟨fun J _ _ => preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun M => (ModuleCat.homEquiv.trans
        (LinearMap.ringLmapEquivSelf k k M).toEquiv).toIso.symm) fun g => by
          ext x
          apply ModuleCat.hom_ext
          ext
          simp [ModuleCat.homEquiv] :
          forget (ModuleCat.{u} k) ≅ _)⟩
  unfold free
  infer_instance

variable (k A B)

/-- The bi-left-exact presheaves are a reflective subcategory of all presheaves. -/
theorem bilex_isRightAdjoint : (bilex k A B).ι.IsRightAdjoint := by
  have : bilex k A B = (bilexMaps k A B).isLocal :=
    funext fun H => propext (isBilex_iff_isLocal H)
  rw [this]
  have : Fact (Cardinal.aleph0 : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have := fun p => isFinitelyPresentable_free (k := k) (A := A) (B := B) p
  have hc : ∀ {p q : A × B} (d : (free p : PairPresheaf k A B) ⟶ free q),
      IsFinitelyPresentable.{u} (cokernel d) := fun {p q} d => by
    have : ∀ j, IsFinitelyPresentable.{u} ((parallelPair d 0).obj j) := by
      rintro (_ | _) <;> dsimp <;> infer_instance
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit (parallelPair d 0)) _
      (hasCardinalLT_of_finite _ _ le_rfl)
  have hsmall : MorphismProperty.IsSmall.{u} (bilexMaps k A B) := by
    have : ∀ b : Bool, MorphismProperty.IsSmall.{u} (cond b
        (MorphismProperty.ofHoms fun i : RelationIndex k A B => cokernel.π i.defect)
        (MorphismProperty.ofHoms fun i : CokernelIndex A B => i.comparison (k := k))) := by
      rintro (_ | _) <;> dsimp <;> infer_instance
    unfold bilexMaps
    rw [sup_eq_iSup]
    infer_instance
  refine MorphismProperty.isRightAdjoint_ι_isLocal _ Cardinal.aleph0 fun X Y f hf => ?_
  rcases hf with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · exact ⟨this _, hc _⟩
  · exact ⟨hc _, hc _⟩

end Linear

end FieldTheoryResults.TVRT

end
