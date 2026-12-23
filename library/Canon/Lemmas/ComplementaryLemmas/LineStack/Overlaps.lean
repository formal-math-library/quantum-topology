import Canon.Lemmas.ComplementaryLemmas.LineStack.UnitCocycle
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Functions on the overlaps of a family
-/

noncomputable section

universe w v u

open CategoryTheory Opposite TensorProduct

namespace ComplementaryLemmas

variable {C : Type w} [Category.{v} C] (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Overlaps of a family of objects over `T`, with functions the tensor products. -/
structure Overlaps {ι : Type u} {X : ι → C} {T : C} (f : ∀ i, X i ⟶ T)
    [∀ i, Algebra (𝒪.obj (op T)) (𝒪.obj (op (X i)))] where
  /-- The overlap. -/
  P (i j : ι) : C
  /-- The first projection. -/
  fst (i j : ι) : P i j ⟶ X i
  /-- The second projection. -/
  snd (i j : ι) : P i j ⟶ X j
  exists_lift {i j : ι} {Y : C} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : b ≫ f j = a ≫ f i) :
    ∃ c, c ≫ fst i j = a ∧ c ≫ snd i j = b
  comp (i j : ι) : snd i j ≫ f j = fst i j ≫ f i
  /-- The functions on the overlap. -/
  ring (i j : ι) :
    𝒪.obj (op (X i)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X j)) ≃+* 𝒪.obj (op (P i j))
  ring_left (i j : ι) (x) : ring i j (x ⊗ₜ 1) = (𝒪.map (fst i j).op).hom x
  ring_right (i j : ι) (y) : ring i j (1 ⊗ₜ y) = (𝒪.map (snd i j).op).hom y
  exists_triple (k i j : ι) : ∃ (Q : C) (a : Q ⟶ X k) (b : Q ⟶ P i j)
    (_ : (b ≫ fst i j) ≫ f i = a ≫ f k)
    (z : 𝒪.obj (op (X k)) ⊗[𝒪.obj (op T)]
      (𝒪.obj (op (X i)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X j))) →+* 𝒪.obj (op Q)),
    Function.Injective z ∧ (∀ x, z (x ⊗ₜ 1) = (𝒪.map a.op).hom x) ∧
      ∀ y, z (1 ⊗ₜ y) = (𝒪.map b.op).hom (ring i j y)

namespace Overlaps

variable {𝒪} {ι : Type u} {X : ι → C} {T : C} {f : ∀ i, X i ⟶ T}
  [∀ i, Algebra (𝒪.obj (op T)) (𝒪.obj (op (X i)))] (P : Overlaps 𝒪 f)

theorem map_ring {i j : ι} {Y : C} (c : Y ⟶ P.P i j) (x : 𝒪.obj (op (X i)))
    (y : 𝒪.obj (op (X j))) : (𝒪.map c.op).hom (P.ring i j (x ⊗ₜ y)) =
      (𝒪.map (c ≫ P.fst i j).op).hom x * (𝒪.map (c ≫ P.snd i j).op).hom y := by
  have h : (x ⊗ₜ[𝒪.obj (op T)] y : _) = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h, map_mul, map_mul, P.ring_left, P.ring_right, op_comp, op_comp, 𝒪.map_comp, 𝒪.map_comp]
  rfl

/-- Functions on all pairs of points with the same image, with a cocycle law. -/
structure Cocycle (f : ∀ i, X i ⟶ T) (t : ∀ ⦃i j : ι⦄ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j),
    b ≫ f j = a ≫ f i → 𝒪.obj (op Y)) : Prop where
  self {i : ι} {Y : C} (a : Y ⟶ X i) : t a a rfl = 1
  mul {i j k : ι} {Y : C} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X k) (hb : b ≫ f j = a ≫ f i)
    (hc : c ≫ f k = a ≫ f i) : t a b hb * t b c (hc.trans hb.symm) = t a c hc
  map {i j : ι} {Y Z : C} (g : Z ⟶ Y) (a : Y ⟶ X i) (b : Y ⟶ X j) (h : b ≫ f j = a ≫ f i)
    (h' : (g ≫ b) ≫ f j = (g ≫ a) ≫ f i) : (𝒪.map g.op).hom (t a b h) = t (g ≫ a) (g ≫ b) h'

variable {t : ∀ ⦃i j : ι⦄ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), b ≫ f j = a ≫ f i → 𝒪.obj (op Y)}

/-- The cocycle on the tensor products. -/
def tensor (t : ∀ ⦃i j : ι⦄ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j),
    b ≫ f j = a ≫ f i → 𝒪.obj (op Y)) (i j : ι) :
    𝒪.obj (op (X i)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X j)) :=
  (P.ring i j).symm (t (P.fst i j) (P.snd i j) (P.comp i j))

theorem map_ring_tensor (ht : Cocycle f t) {i j : ι} {Y : C} {a : Y ⟶ X i} {b : Y ⟶ X j}
    (h : b ≫ f j = a ≫ f i) {c : Y ⟶ P.P i j} (hc : c ≫ P.fst i j = a) (hc' : c ≫ P.snd i j = b) :
    (𝒪.map c.op).hom (P.ring i j (P.tensor t i j)) = t a b h := by
  subst hc hc'
  rw [tensor, RingEquiv.apply_symm_apply]
  exact ht.map c _ _ _ h

theorem isCocycle (ht : Cocycle f t) : UnitCocycle.IsCocycle (P.tensor t) := fun k i j => by
  obtain ⟨Q, a, b, h, z, hz, hz', hz''⟩ := P.exists_triple k i j
  have hb : (b ≫ P.snd i j) ≫ f j = (b ≫ P.fst i j) ≫ f i := by
    rw [Category.assoc, P.comp, Category.assoc]
  obtain ⟨c, hc, hc'⟩ := P.exists_lift a (b ≫ P.fst i j) h
  obtain ⟨d, hd, hd'⟩ := P.exists_lift a (b ≫ P.snd i j) (hb.trans h)
  have hz3 (p : 𝒪.obj (op (X k))) (q : 𝒪.obj (op (X i)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X j))) :
      z (p ⊗ₜ q) = (𝒪.map a.op).hom p * (𝒪.map b.op).hom (P.ring i j q) := by
    rw [← hz', ← hz'', ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hl (x : 𝒪.obj (op (X k)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X i))) :
      z ((UnitCocycle.twist (P.tensor t) i j).lTensor _ x) =
      (𝒪.map c.op).hom (P.ring k i x) * (𝒪.map b.op).hom (P.ring i j (P.tensor t i j)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul p q =>
      rw [LinearMap.lTensor_tmul, hz3, P.map_ring, hc, hc']
      change _ * (𝒪.map b.op).hom (P.ring i j (P.tensor t i j * (q ⊗ₜ 1))) = _
      rw [map_mul, map_mul, P.ring_left, op_comp, 𝒪.map_comp, mul_assoc,
        mul_comm ((𝒪.map b.op).hom _)]
      rfl
  have hr (x : 𝒪.obj (op (X k)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X j))) :
      z ((UnitCocycle.right (R := 𝒪.obj (op T)) (A := fun i => 𝒪.obj (op (X i))) i j).lTensor _ x) =
        (𝒪.map d.op).hom (P.ring k j x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q =>
      rw [LinearMap.lTensor_tmul, hz3, P.map_ring, hd, hd', op_comp, 𝒪.map_comp]
      exact congrArg _ (congrArg _ (P.ring_right i j q))
  refine hz ?_
  rw [hl, hr, P.map_ring_tensor ht h hc hc', P.map_ring_tensor ht hb rfl rfl,
    P.map_ring_tensor ht (hb.trans h) hd hd', ht.mul]

theorem lmul_tensor (ht : Cocycle f t) (k : ι) :
    Algebra.TensorProduct.lmul' (𝒪.obj (op T)) (P.tensor t k k) = 1 := by
  obtain ⟨c, hc, hc'⟩ := P.exists_lift (𝟙 (X k)) (𝟙 (X k)) rfl
  have h (x : 𝒪.obj (op (X k)) ⊗[𝒪.obj (op T)] 𝒪.obj (op (X k))) :
      Algebra.TensorProduct.lmul' (𝒪.obj (op T)) x = (𝒪.map c.op).hom (P.ring k k x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q =>
      rw [P.map_ring, hc, hc', op_id, 𝒪.map_id]
      rfl
  rw [h, P.map_ring_tensor ht rfl hc hc', ht.self]

/-- The families that agree up to a cocycle do so on all pairs of points with the same image. -/
theorem map_mul_of_mem_sections (ht : Cocycle f t) {s : ∀ i, 𝒪.obj (op (X i))}
    (hs : s ∈ UnitCocycle.sections (P.tensor t)) {i j : ι} {Y : C} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (h : b ≫ f j = a ≫ f i) :
    (𝒪.map a.op).hom (s i) * t a b h = (𝒪.map b.op).hom (s j) := by
  obtain ⟨c, hc, hc'⟩ := P.exists_lift a b h
  have h' := congrArg (fun x => (𝒪.map c.op).hom (P.ring i j x))
    (UnitCocycle.mem_sections.1 hs i j)
  simp only [map_mul, P.map_ring, P.map_ring_tensor ht h hc hc', hc, hc', map_one, mul_one,
    one_mul] at h'
  rw [mul_comm, h']

variable [Finite ι] [∀ i, Module.Flat (𝒪.obj (op T)) (𝒪.obj (op (X i)))]

/-- The families that agree up to a cocycle form an invertible module. -/
theorem invertible_sections (ht : Cocycle f t)
    (halg : ∀ i r, algebraMap (𝒪.obj (op T)) (𝒪.obj (op (X i))) r = (𝒪.map (f i).op).hom r)
    (hf : (Presieve.ofArrows X f).IsSheafFor (𝒪 ⋙ forget CommRingCat))
    (hI : ∀ I : Ideal (𝒪.obj (op T)), (∀ k, I.map (𝒪.map (f k).op).hom = ⊤) → I = ⊤) :
    Module.Invertible (𝒪.obj (op T)) (UnitCocycle.sections (P.tensor t)) := by
  rw [Presieve.isSheafFor_arrows_iff] at hf
  let t' : ∀ ⦃i j : ι⦄ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), b ≫ f j = a ≫ f i → 𝒪.obj (op Y) :=
    fun i j Y a b h => t b a h.symm
  have ht' : Cocycle f t' :=
    { self := fun a => ht.self a
      mul := fun a b c hb hc => (mul_comm _ _).trans (ht.mul c b a _ _)
      map := fun g a b h h' => ht.map g b a h.symm h'.symm }
  have : FaithfulSMul (𝒪.obj (op T)) (∀ i, 𝒪.obj (op (X i))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun r r' h =>
      (hf (fun i => (𝒪.map (f i).op).hom r) fun i j Y a b hab => by
        have h' := congrArg (fun g => (𝒪.map g.op).hom r) hab
        simp only [op_comp, 𝒪.map_comp] at h'
        exact h').unique (fun _ => rfl) fun i => by
          have h' := congrFun h i
          exact (halg i r').symm.trans (h'.symm.trans (halg i r))
  refine UnitCocycle.invertible (P.isCocycle ht) (P.isCocycle ht') ?_ (P.lmul_tensor ht)
    (P.lmul_tensor ht') (fun s hs => ?_) fun I h => hI I fun k => ?_
  · refine funext fun i => funext fun j => ?_
    refine (map_mul (P.ring i j).symm _ _).symm.trans ((congrArg _ ?_).trans (map_one _))
    exact (ht.mul _ _ _ (P.comp i j) rfl).trans (ht.self _)
  · have h1 : Cocycle f (fun _ _ (Y : C) _ _ _ => (1 : 𝒪.obj (op Y))) :=
      ⟨fun _ => rfl, fun _ _ _ _ _ => one_mul _, fun _ _ _ _ _ => map_one _⟩
    have h2 : P.tensor (fun _ _ (Y : C) _ _ _ => (1 : 𝒪.obj (op Y))) = 1 :=
      funext fun i => funext fun j => map_one (P.ring i j).symm
    obtain ⟨r, hr, -⟩ := hf s fun i j Y a b hab =>
      (mul_one _).symm.trans (P.map_mul_of_mem_sections h1 (h2 ▸ hs) a b hab.symm)
    exact ⟨r, funext fun i => (halg i r).trans (hr i)⟩
  · rw [← h k]
    exact congrArg (fun g => I.map g) (RingHom.ext fun r => (halg k r).symm)

end Overlaps

end ComplementaryLemmas
