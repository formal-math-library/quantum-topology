import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.PushTensor
import Canon.Lemmas.DerivedGeometry.SupportConditions.FlatColimitPairing
import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution

/-!
# The pairing of maps out of an object with the evaluations of its twists

Let `z` be twists of `x` indexed by a system `V` of modules over a nerve of rings, with additive
evaluations `κ` sending an element of a module to a map from the twist to `x` at a level.  A map
out of `x` and an element give a map out of the twist.  When the transition maps of the system are
sums of products of forms and elements, and the maps of the twists the corresponding sums, every
map out of a twist comes from the pairing at a later stage and what the pairing kills dies at a
later stage.

## Main results

* `DerivedGeometry.SupportConditions.exists_sum_transition`: transition maps as sums of products.
* `DerivedGeometry.SupportConditions.exists_twistPairing`: the pairing, in the form used by the
  detection by twists.
-/

universe v' v u' u uU

noncomputable section

open CategoryTheory Opposite Simplicial FintypeCat TensorProduct
open CategoryTheory.Pretriangulated

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{uU}} {ι : Type uU} [Preorder ι] [IsDirectedOrder ι]
  (V : ι ⥤ NerveModule U)

/-- In a system with injective maps to the functions at a set with a point added, flat over those
at the set, the transition maps are at later stages sums of products of forms and elements. -/
theorem exists_sum_transition [Nonempty ι]
    (p : ∀ a (R : FintypeCat.{0}), (eval U R).obj (V.obj a) →+ U.obj ((appendRight point).obj R))
    (hp : ∀ a R (r : U.obj R) x, p a R (r • x) = U.map (inlHom R point) r * p a R x)
    (hpt : ∀ {a b} (h : a ≤ b) R x, p b R ((eval U R).map (V.map (homOfLE h)) x) = p a R x)
    (hinj : ∀ a R, Function.Injective (p a R))
    (R : FintypeCat.{0}) (hflat : (U.map (inlHom R point)).hom.Flat)
    (hV : ∀ a, Module.FinitePresentation (U.obj R) ((eval U R).obj (V.obj a)))
    (hunion : ∀ c, ∃ a x, p a R x = c) (a : ι) :
    ∃ (b : ι) (h : a ≤ b) (k : ℕ)
      (f : Fin k → ((eval U R).obj (V.obj a) →ₗ[U.obj R] U.obj R))
      (g : Fin k → (eval U R).obj (V.obj b)),
      ∀ x, (eval U R).map (V.map (homOfLE h)) x = ∑ i, f i x • g i := by
  classical
  let : Algebra (U.obj R) (U.obj ((appendRight point).obj R)) :=
    (U.map (inlHom R point)).hom.toAlgebra
  have : Module.Flat (U.obj R) (U.obj ((appendRight point).obj R)) := hflat
  let W (a : ι) := (eval U R).obj (V.obj a)
  let t (a b : ι) (h : a ≤ b) : W a →ₗ[U.obj R] W b :=
    ((eval U R).map (V.map (homOfLE h))).hom
  let q (a : ι) : W a →ₗ[U.obj R] U.obj ((appendRight point).obj R) :=
    { toFun := p a R, map_add' := map_add _, map_smul' := fun r x => hp a R r x }
  have htt : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c) x, t b c h' (t a b h x) = t a c (h.trans h') x :=
    fun {a b c} h h' x => hinj c R (((hpt h' R _).trans (hpt h R x)).trans
      (hpt (h.trans h') R x).symm)
  have : DirectedSystem (fun a => W a) (t · · ·) :=
    ⟨fun a x => hinj a R (hpt le_rfl R x), fun _ _ _ h h' x => htt h h' x⟩
  obtain ⟨b, h, k, f, g, hfg⟩ := exists_transition_factor_finiteFree q
    (fun a b h => LinearMap.ext fun x => hpt h R x) hunion
    (fun a x hx => ⟨a, le_rfl, (congrArg _ (hinj a R (hx.trans (map_zero _).symm))).trans
      (map_zero _)⟩) a
  refine ⟨b, h, k, fun i => LinearMap.proj i ∘ₗ f,
    fun i => g (Pi.single (M := fun _ => U.obj R) i 1), fun x => ?_⟩
  refine (LinearMap.congr_fun hfg x).trans ?_
  change g (f x) = _
  conv_lhs => rw [pi_eq_sum_univ' (f x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

variable {S : Type u} [Category.{v} S] [Preadditive S] {E : ℕ → Type u'}
  [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)] {G : ∀ n, S ⥤ E n}
  (z : ιᵒᵖ ⥤ S) {x : S} (y : ℤ → S) (M : ℤ → NerveModule U)

/-- **The pairing with the evaluations of the twists.** -/
theorem exists_twistPairing
    (A : ∀ a, SimplexTransport G (z.obj (op a))) (A' : SimplexTransport G x)
    (hact : ∀ a j n (i : Fin (n + 2)) (f : (G n).obj (z.obj (op a)) ⟶ (G n).obj x)
      (g : (G n).obj x ⟶ (G n).obj (y j)),
      (A a).act (SimplexCategory.δ i) (y j) (f ≫ g) =
        (A a).act (SimplexCategory.δ i) x f ≫ A'.act (SimplexCategory.δ i) (y j) g)
    (σ : ∀ n : ℕ, U.obj (ofSimplex.obj ⦋n⦌) → ((G n).obj x ⟶ (G n).obj x))
    (κ : ∀ a (n : ℕ), (eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →+
      ((G n).obj (z.obj (op a)) ⟶ (G n).obj x))
    (hκσ : ∀ a n (r : U.obj (ofSimplex.obj ⦋n⦌)) v, κ a n (r • v) = κ a n v ≫ σ n r)
    (hκT : ∀ {a b} (h : a ≤ b) n v, (G n).map (z.map (homOfLE h).op) ≫ κ a n v =
      κ b n ((eval U _).map (V.map (homOfLE h)) v))
    (hκθ : ∀ a n (i : Fin (n + 2)) v, (A a).act (SimplexCategory.δ i) x (κ a n v) =
      κ a (n + 1) (transition (V.obj a) (ofSimplex.map (SimplexCategory.δ i)) v))
    (m : ∀ j (n : ℕ), (eval U (ofSimplex.obj ⦋n⦌)).obj (M j) ≃+
      ((G n).obj x ⟶ (G n).obj (y j)))
    (hmσ : ∀ j n (r : U.obj (ofSimplex.obj ⦋n⦌)) w, m j n (r • w) = σ n r ≫ m j n w)
    (hmθ : ∀ j n (i : Fin (n + 2)) w, A'.act (SimplexCategory.δ i) (y j) (m j n w) =
      m j (n + 1) (transition (M j) (ofSimplex.map (SimplexCategory.δ i)) w))
    (hsum : ∀ a (n : ℕ), ∃ (b : ι) (h : a ≤ b) (k : ℕ)
      (f : Fin k → ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →ₗ[U.obj (ofSimplex.obj ⦋n⦌)]
        U.obj (ofSimplex.obj ⦋n⦌)))
      (g : Fin k → (eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj b))
      (s : Fin k → ((G n).obj x ⟶ (G n).obj (z.obj (op a)))),
      (∀ v, (eval U _).map (V.map (homOfLE h)) v = ∑ i, f i v • g i) ∧
      (∀ i v, s i ≫ κ a n v = σ n (f i v)) ∧
      (G n).map (z.map (homOfLE h).op) = ∑ i, κ b n (g i) ≫ s i) :
    ∃ α : ∀ a j n, TensorProduct (U.obj (ofSimplex.obj ⦋n⦌))
      ((eval U (ofSimplex.obj ⦋n⦌)).obj (M j)) ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a)) →+
        ((G n).obj (z.obj (op a)) ⟶ (G n).obj (y j)),
      (∀ a j n w v, α a j n (w ⊗ₜ v) = κ a n v ≫ m j n w) ∧
      (∀ {a b} (h : a ≤ b) j n w, (G n).map (z.map (homOfLE h).op) ≫ α a j n w =
        α b j n (((eval U _).map (V.map (homOfLE h))).hom.lTensor _ w)) ∧
      (∀ a j n (i : Fin (n + 2)) w v,
        (A a).act (SimplexCategory.δ i) (y j) (α a j n (w ⊗ₜ v)) =
          α a j (n + 1) (transition (M j) (ofSimplex.map (SimplexCategory.δ i)) w ⊗ₜ
            transition (V.obj a) (ofSimplex.map (SimplexCategory.δ i)) v)) ∧
      ∀ a j n, ∃ b, ∃ h : a ≤ b,
        (∀ f, ∃ w, (G n).map (z.map (homOfLE h).op) ≫ f = α b j n w) ∧
        ∀ w, α a j n w = 0 →
          ((eval U _).map (V.map (homOfLE h))).hom.lTensor _ w = 0 := by
  classical
  let α (a : ι) (j : ℤ) (n : ℕ) : TensorProduct (U.obj (ofSimplex.obj ⦋n⦌))
      ((eval U (ofSimplex.obj ⦋n⦌)).obj (M j)) ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a)) →+
        ((G n).obj (z.obj (op a)) ⟶ (G n).obj (y j)) := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun w => AddMonoidHom.mk' (fun v => κ a n v ≫ m j n w)
        fun v v' => by rw [map_add, Preadditive.add_comp])
      fun w w' => AddMonoidHom.ext fun v => by
        change κ a n v ≫ m j n (w + w') = κ a n v ≫ m j n w + κ a n v ≫ m j n w'
        rw [map_add, Preadditive.comp_add])
    fun r w v => by
      change κ a n v ≫ m j n (r • w) = κ a n (r • v) ≫ m j n w
      rw [hκσ, hmσ, Category.assoc]
  refine ⟨α, fun _ _ _ _ _ => rfl, fun {a b} h j n w => ?_, fun a j n i w v => ?_,
    fun a j n => ?_⟩
  · induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, Limits.comp_zero]
    | tmul w v =>
      change _ ≫ κ a n v ≫ m j n w = κ b n _ ≫ m j n w
      rw [← Category.assoc, hκT]
    | add w w' hw hw' => rw [map_add, Preadditive.comp_add, hw, hw', map_add, map_add]
  · change (A a).act _ _ (κ a n v ≫ m j n w) = κ a (n + 1) _ ≫ m j (n + 1) _
    rw [hact, hκθ, hmθ]
  · obtain ⟨b, h, k, f, g, s, ht, hs, hz⟩ := hsum a n
    refine ⟨b, h, fun φ => ⟨∑ i, (m j n).symm (s i ≫ φ) ⊗ₜ g i, ?_⟩, fun w hw => ?_⟩
    · rw [hz, Preadditive.sum_comp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = κ b n (g i) ≫ m j n ((m j n).symm (s i ≫ φ))
      rw [AddEquiv.apply_symm_apply, Category.assoc]
    · let c (i : Fin k) := (TensorProduct.rid _ _).toLinearMap ∘ₗ (f i).lTensor
        ((eval U (ofSimplex.obj ⦋n⦌)).obj (M j))
      have hc : ∀ i, m j n (c i w) = s i ≫ α a j n w := fun i => by
        clear hw
        induction w using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero, Limits.comp_zero]
        | tmul w v =>
          change m j n (f i v • w) = s i ≫ κ a n v ≫ m j n w
          rw [hmσ, ← Category.assoc, hs]
        | add w w' hw hw' => rw [map_add, map_add, hw, hw', map_add, Preadditive.comp_add]
      have hsum' : ((eval U _).map (V.map (homOfLE h))).hom.lTensor _ w = ∑ i, c i w ⊗ₜ g i := by
        clear hw hc
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul w v =>
          refine (LinearMap.lTensor_tmul _ _ _ _).trans ((congrArg (w ⊗ₜ ·) (ht v)).trans ?_)
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change w ⊗ₜ (f i v • g i) = (f i v • w) ⊗ₜ g i
          rw [TensorProduct.smul_tmul]
        | add w w' hw hw' => simp [map_add, hw, hw', TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [hsum']
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(m j n).injective ((hc i).trans (by rw [hw, Limits.comp_zero, map_zero])),
        TensorProduct.zero_tmul]

end DerivedGeometry.SupportConditions

end
