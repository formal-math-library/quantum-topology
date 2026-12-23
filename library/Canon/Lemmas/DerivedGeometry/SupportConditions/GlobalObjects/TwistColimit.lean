import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.PushTensor
import Mathlib.LinearAlgebra.TensorProduct.DirectLimit

/-!
# The colimit of the maps out of twists

Let `V` be a directed system of modules over a nerve with union the functions at the sets with a
point added, `M` a module and `W` a system of groups over it with natural maps from `M ⊗ V`, to
which every element of a stage is attached at a later stage and whose kernels die at later stages
(the output of `exists_later_preimage_and_exists_later_eq_zero`). Then the colimit of `W` is `M`
tensored with the functions pushed forward from the point, compatibly with the maps of simplices:
the input of the detection by twists.

## Main results

* `DerivedGeometry.SupportConditions.NerveModule.exists_twist_colimit`
-/

universe w u

noncomputable section

open CategoryTheory Opposite FintypeCat Simplicial
open TensorProduct (comm)

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- **The colimit of a system receiving the twists.** -/
theorem exists_twist_colimit {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (V : ι ⥤ NerveModule U)
    (p : ∀ a (S : FintypeCat.{0}), (eval U S).obj (V.obj a) →+ U.obj ((appendRight point).obj S))
    (hp : ∀ a S (r : U.obj S) x, p a S (r • x) = U.map (inlHom S point) r * p a S x)
    (hpθ : ∀ a {S S' : FintypeCat.{0}} (f : S ⟶ S') x,
      p a S' (transition (V.obj a) f x) = U.map ((appendRight point).map f) (p a S x))
    (hpt : ∀ {a b} (h : a ≤ b) S x, p b S ((eval U S).map (V.map (homOfLE h)) x) = p a S x)
    (hinj : ∀ a S, Function.Injective (p a S))
    (hunion : ∀ (S : FintypeCat.{0}), S → ∀ c, ∃ a x, p a S x = c) (M : NerveModule U)
    {W : ι → ℕ → Type w} [∀ a n, AddCommGroup (W a n)]
    (T : ∀ {a b}, a ≤ b → ∀ n, W a n →+ W b n)
    (hT : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c) n y, T h' n (T h n y) = T (h.trans h') n y)
    (act : ∀ a (n : ℕ), Fin (n + 2) → W a n →+ W a (n + 1))
    (hactT : ∀ {a b} (h : a ≤ b) n i y, T h (n + 1) (act a n i y) = act b n i (T h n y))
    (α : ∀ a n, TensorProduct (U.obj (ofSimplex.obj ⦋n⦌)) ((eval U (ofSimplex.obj ⦋n⦌)).obj M)
      ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a)) →+ W a n)
    (hαT : ∀ {a b} (h : a ≤ b) n x,
      T h n (α a n x) = α b n (((eval U _).map (V.map (homOfLE h))).hom.lTensor _ x))
    (hαθ : ∀ a n i x v, act a n i (α a n (x ⊗ₜ v)) =
      α a (n + 1) (transition M (ofSimplex.map (SimplexCategory.δ i)) x ⊗ₜ
        transition (V.obj a) (ofSimplex.map (SimplexCategory.δ i)) v))
    (hlater : ∀ a n, ∃ b, ∃ h : a ≤ b, (∀ y, ∃ x, T h n y = α b n x) ∧
      ∀ x, α a n x = 0 → ((eval U _).map (V.map (homOfLE h))).hom.lTensor _ x = 0) :
    ∃ β : ∀ a n, W a n →+ (pushTensor M point).obj (ofSimplex.obj ⦋n⦌),
      (∀ a n i y, β a (n + 1) (act a n i y) =
        (pushTensor M point).map (ofSimplex.map (SimplexCategory.δ i)) (β a n y)) ∧
      (∀ {a b} (h : a ≤ b) n y, β b n (T h n y) = β a n y) ∧
      (∀ n z, ∃ a y, β a n y = z) ∧
      ∀ a n y, β a n y = 0 → ∃ b, ∃ h : a ≤ b, T h n y = 0 := by
  classical
  let σ (n : ℕ) : FintypeCat.{0} := ofSimplex.obj ⦋n⦌
  let C (n : ℕ) := U.obj (σ n)
  let h₀ (n : ℕ) := (eval U (σ n)).obj M
  let P (n : ℕ) := (restrictScalars (U.map (inlHom (σ n) point)).hom).obj
    (ModuleCat.of (U.obj ((appendRight point).obj (σ n))) (U.obj ((appendRight point).obj (σ n))))
  let V' (a : ι) (n : ℕ) := (eval U (σ n)).obj (V.obj a)
  let t (n : ℕ) (a b : ι) (h : a ≤ b) : V' a n →ₗ[C n] V' b n :=
    ((eval U (σ n)).map (V.map (homOfLE h))).hom
  let pl (a : ι) (n : ℕ) : V' a n →ₗ[C n] P n :=
    { toFun := p a (σ n), map_add' := map_add _, map_smul' := hp a (σ n) }
  have tt : ∀ n {a b c} (h : a ≤ b) (h' : b ≤ c), t n b c h' ∘ₗ t n a b h = t n a c (h.trans h') :=
    fun n a b c h h' ↦ LinearMap.ext fun v ↦ hinj c _ (((hpt h' _ _).trans (hpt h _ v)).trans
      (hpt (h.trans h') _ v).symm)
  have hplt : ∀ n {a b} (h : a ≤ b) x, (pl b n).lTensor (h₀ n)
      ((t n a b h).lTensor (h₀ n) x) = (pl a n).lTensor (h₀ n) x := fun n a b h x ↦ by
    have e : pl b n ∘ₗ t n a b h = pl a n := LinearMap.ext fun v ↦ hpt h _ v
    rw [← e, LinearMap.lTensor_comp]
    rfl
  -- the union of the tensor products
  have hj : ∀ n, (∀ z : TensorProduct (C n) (h₀ n) (P n), ∃ a x, (pl a n).lTensor (h₀ n) x = z) ∧
      ∀ a x, (pl a n).lTensor (h₀ n) x = 0 →
        ∃ b, ∃ h : a ≤ b, (t n a b h).lTensor (h₀ n) x = 0 := fun n ↦ by
    have ht0 : ∀ a, t n a a le_rfl = LinearMap.id :=
      fun a ↦ LinearMap.ext fun v ↦ hinj a _ (hpt le_rfl _ v)
    have : DirectedSystem (fun a ↦ V' a n) fun a b h ↦ t n a b h :=
      ⟨fun a v ↦ LinearMap.congr_fun (ht0 a) v,
        fun a b c h h' v ↦ LinearMap.congr_fun (tt n h h') v⟩
    have : DirectedSystem (fun a ↦ TensorProduct (C n) (h₀ n) (V' a n))
        fun a b h ↦ (t n a b h).lTensor (h₀ n) :=
      ⟨fun a x ↦ by simp [ht0 a], fun a b c h h' x ↦ by
        rw [← tt n h h', LinearMap.lTensor_comp]; rfl⟩
    have hpl : ∀ a b (h : a ≤ b) v, pl b n (t n a b h v) = pl a n v := fun a b h v ↦ hpt h _ v
    let e : Module.DirectLimit (fun a ↦ V' a n) (t n) ≃ₗ[C n] P n := LinearEquiv.ofBijective
      (Module.DirectLimit.lift (C n) ι (fun a ↦ V' a n) (t n) (fun a ↦ pl a n) hpl) (by
      refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun c ↦ ?_⟩
      · obtain ⟨a, v, rfl⟩ := Module.DirectLimit.exists_of z
        have hv := ((Module.DirectLimit.lift_of (fun a ↦ pl a n) hpl v).symm.trans hz).trans
          (map_zero (pl a n)).symm
        rw [hinj a _ hv, map_zero]
      · obtain ⟨a, v, hv⟩ := hunion (σ n) (0 : Fin (n + 1)) c
        exact ⟨Module.DirectLimit.of _ ι _ (t n) a v, (Module.DirectLimit.lift_of _ _ _).trans hv⟩)
    let E := (e.lTensor (h₀ n)).symm ≪≫ₗ TensorProduct.directLimitRight (t n) (h₀ n)
    have hE : ∀ a x, E ((pl a n).lTensor (h₀ n) x) = Module.DirectLimit.of _ ι _ _ a x :=
        fun a x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m v =>
        have : e.symm (pl a n v) = Module.DirectLimit.of (C n) ι _ (t n) a v :=
          e.symm_apply_eq.2 (Module.DirectLimit.lift_of (fun a ↦ pl a n) hpl v).symm
        simp [E, this]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    refine ⟨fun z ↦ ?_, fun a x hx ↦ Module.DirectLimit.of.zero_exact
      ((hE a x).symm.trans (by rw [hx, map_zero]))⟩
    obtain ⟨a, x, hx⟩ := Module.DirectLimit.exists_of (E z)
    exact ⟨a, x, E.injective ((hE a x).trans hx)⟩
  let j (a : ι) (n : ℕ) (x : TensorProduct (C n) (h₀ n) (V' a n)) :
      (pushTensor M point).obj (σ n) := comm (C n) (h₀ n) (P n) ((pl a n).lTensor (h₀ n) x)
  have indep : ∀ {a b b'} (h : a ≤ b) (h' : a ≤ b') n (y : W a n) x x',
      T h n y = α b n x → T h' n y = α b' n x' → j b n x = j b' n x' := by
    intro a b b' h h' n y x x' hx hx'
    obtain ⟨d, hd, hd'⟩ := exists_ge_ge b b'
    obtain ⟨c, hc, -, h₂⟩ := hlater d n
    have hh : α d n ((t n b d hd).lTensor _ x - (t n b' d hd').lTensor _ x') = 0 := by
      refine (map_sub (α d n) _ _).trans (sub_eq_zero.2 ((hαT hd n x).symm.trans
        (Eq.trans ?_ (hαT hd' n x'))))
      rw [← hx, ← hx', hT, hT]
    have h1 := congrArg ((pl c n).lTensor (h₀ n)) (h₂ _ hh)
    rw [hplt n hc, map_zero, map_sub, hplt n hd, hplt n hd', sub_eq_zero] at h1
    exact congrArg (comm (C n) (h₀ n) (P n)) h1
  choose st hst hel hdie using hlater
  choose el hel using hel
  have j_add : ∀ a n x x', j a n (x + x') = j a n x + j a n x' := fun a n x x' ↦
    (congrArg (comm (C n) (h₀ n) (P n)) (map_add _ x x')).trans (map_add _ _ _)
  have jt : ∀ n {a b} (h : a ≤ b) x, j b n ((t n a b h).lTensor _ x) = j a n x :=
    fun n a b h x ↦ congrArg (comm (C n) (h₀ n) (P n)) (hplt n h x)
  have βadd : ∀ a n y y', j (st a n) n (el a n (y + y')) =
      j (st a n) n (el a n y) + j (st a n) n (el a n y') := fun a n y y' ↦ by
    rw [← j_add]
    exact indep (hst a n) (hst a n) n (y + y') _ _ (hel a n _)
      (by rw [map_add, map_add, ← hel, ← hel])
  let β a n : W a n →+ (pushTensor M point).obj (σ n) :=
    AddMonoidHom.mk' (fun y ↦ j (st a n) n (el a n y)) (βadd a n)
  have hβα : ∀ b n x, β b n (α b n x) = j b n x := fun b n x ↦ by
    have h1 := hαT (hst b n) n x
    exact (indep (hst b n) (hst b n) n (α b n x) _ _ (hel b n _) h1).trans (jt n (hst b n) x)
  have hβT : ∀ {a b} (h : a ≤ b) n y, β b n (T h n y) = β a n y := fun {a b} h n y ↦
    indep (h.trans (hst b n)) (hst a n) n y _ _ ((hT h _ n y).symm.trans (hel b n _)) (hel a n y)
  refine ⟨β, fun a n i y ↦ ?_, hβT, fun n z ↦ ?_, fun a n y hy ↦ ?_⟩
  · let θ : (⦋n⦌ : SimplexCategory) ⟶ ⦋n + 1⦌ := SimplexCategory.δ i
    let m := n + 1
    have key : ∀ b x, β b m (act b n i (α b n x)) =
        (pushTensor M point).map (ofSimplex.map θ) (j b n x) := fun b x ↦ by
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, map_zero]
        exact (map_zero _).symm.trans (congrArg _ ((congrArg (comm (C n) (h₀ n) (P n))
          (map_zero _)).trans (map_zero _)).symm)
      | tmul x v =>
        rw [hαθ, hβα]
        refine Eq.trans ?_ (pushTensorMap_tmul M point (ofSimplex.map θ) _ _).symm
        exact congrArg (fun c : U.obj ((appendRight point).obj (σ m)) ↦
          c ⊗ₜ[U.obj (σ m),(U.map (inlHom (σ m) point)).hom]
            (transition M (ofSimplex.map θ) x)) (hpθ b (ofSimplex.map θ) v)
      | add x x' hx hx' =>
        rw [map_add, map_add, map_add, hx, hx', j_add]
        exact (map_add _ _ _).symm
    rw [← hβT (hst a n) (n + 1), hactT, hel]
    exact key _ _
  · obtain ⟨z, rfl⟩ := (comm (C n) (h₀ n) (P n)).surjective z
    obtain ⟨a, x, rfl⟩ := (hj n).1 z
    exact ⟨a, α a n x, hβα a n x⟩
  · have h1 : (pl (st a n) n).lTensor (h₀ n) (el a n y) = 0 :=
      (comm (C n) (h₀ n) (P n)).injective (hy.trans (map_zero _).symm)
    obtain ⟨b, hb, hb'⟩ := (hj n).2 _ _ h1
    refine ⟨b, (hst a n).trans hb, ?_⟩
    rw [← hT (hst a n) hb, hel, hαT]
    exact (congrArg (α b n) hb').trans (map_zero _)

end DerivedGeometry.SupportConditions.NerveModule

end
