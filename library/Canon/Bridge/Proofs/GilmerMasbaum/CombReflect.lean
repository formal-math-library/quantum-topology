/-
Reflection in a horizontal line exchanges the forks and merges of lollipop combs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopForks

/-!
# The reflection of stable tangles

Reflection of diagrams in a horizontal line reverses composition and keeps strands on the right,
so it is an anti-automorphism of the stable tangles.  It fixes the strands put on the left and the
idempotents, exchanges cup and cap, and so turns forks into merges.

## Main results

* `Canon.TL.exists_stableReflect`: the anti-automorphism;
* `Canon.TL.stableOf_reflect_eq_lollipopMergePath`: it turns a comb of forks into one of merges;
* `Canon.TL.stableOf_reflect_petalIdem`: it fixes the idempotents of petals.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace StrandShift

variable {K : Type*} [Field K] (q : Kˣ) {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A) {τ : A →ₗ[K] A}
  (hmul : ∀ x y, τ (x * y) = τ y * τ x) (hone : τ 1 = 1)
  (hsh : ∀ x, τ (S.shift x) = S.shift (τ x)) (hcup : τ S.cup = S.cap) (hcap : τ S.cap = S.cup)
include hmul hone hsh hcup hcap

omit hmul hone hcup hcap in
theorem antiMap_sh (i : ℕ) (x : A) : τ (S.sh i x) = S.sh i (τ x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [sh_succ, sh_succ, ih, hsh]

theorem antiMap_projection (n : ℕ) : τ (S.projection q n) = S.projection q n := by
  induction n with
  | zero => exact hone
  | succ n ih =>
    rw [projection, map_add, map_smul, hmul, hmul, antiMap_sh S hsh, hmul, hcup, hcap, ih,
      mul_assoc]

omit hcap in
theorem antiMap_arcCup (x : ℕ) : τ (S.arcCup x) = S.arcCap x := by
  induction x with
  | zero => exact hone
  | succ x ih => rw [arcCup_succ, arcCap_succ, hmul, antiMap_sh S hsh, hcup, ih]

theorem antiMap_fork (x y z : ℕ) : τ (S.fork q x y z) = S.merge q x y z := by
  rw [fork, merge, hmul, hmul, hmul, antiMap_projection q S hmul hone hsh hcup hcap,
    antiMap_projection q S hmul hone hsh hcup hcap, antiMap_sh S hsh,
    antiMap_sh S hsh, antiMap_projection q S hmul hone hsh hcup hcap,
    antiMap_arcCup S hmul hone hsh hcup,
    S.projection_comm q (S.projection q (y + z)) le_rfl, mul_assoc]

/-- An anti-automorphism exchanging cup and cap turns a comb of forks into one of merges. -/
theorem antiMap_lollipopForkPath (a s p : ℕ → ℕ) (t : ℕ) :
    τ (S.lollipopForkPath q a s p t) = S.lollipopMergePath q a s p t := by
  induction t with
  | zero => exact hone
  | succ t ih =>
    rw [lollipopForkPath, lollipopMergePath, hmul, hmul, antiMap_sh S hsh, forkOf, forkOf,
      mergeOf, mergeOf, antiMap_fork q S hmul hone hsh hcup hcap,
      antiMap_fork q S hmul hone hsh hcup hcap, ih]

end StrandShift

namespace TL

variable {K : Type*} [Field K] {δ : K}

/-- A family of linear maps reflecting the diagrams. -/
theorem reflect_comp_of_diagram
    {R : ∀ n m : ℕ, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ m ⟶ TLCat.of δ n)}
    (hR : ∀ n m (D : PlanarMatching n m), R n m (diagram δ D) = diagram δ D.reflect) {n m k : ℕ}
    (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ m ⟶ TLCat.of δ k) :
    R n k (f ≫ g) = R m k g ≫ R n m f := by
  induction f using hom_induction with
  | h0 => simp
  | hadd _ _ h h' => simp [h, h']
  | hsingle D a =>
    induction g using hom_induction with
    | h0 => simp
    | hadd _ _ h h' => simp only [Preadditive.comp_add, Preadditive.add_comp, map_add, h, h']
    | hsingle E b =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul, hR, diagram_comp,
        PlanarMatching.reflect_comp, PlanarMatching.loopCount_reflect]
      simp only [smul_smul]
      congr 1
      ring

/-- Reflecting keeps tensor products. -/
theorem reflect_tensorHom_of_diagram
    {R : ∀ n m : ℕ, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ m ⟶ TLCat.of δ n)}
    (hR : ∀ n m (D : PlanarMatching n m), R n m (diagram δ D) = diagram δ D.reflect)
    {n m n' m' : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    R _ _ (tensorHom δ f g) = tensorHom δ (R n m f) (R n' m' g) := by
  simp only [tensorHom_eq]
  induction f using hom_induction with
  | h0 => simp
  | hadd _ _ h h' => simp [h, h']
  | hsingle D a =>
    induction g using hom_induction with
    | h0 => simp
    | hadd _ _ h h' => simp only [map_add, h, h']
    | hsingle E b =>
      simp [← tensorHom_eq, hR, PlanarMatching.reflect_tensor, map_smul, smul_smul]

/-- **Reflection is an anti-automorphism of the stable tangles.** -/
theorem exists_stableReflect
    {R : ∀ n m : ℕ, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ m ⟶ TLCat.of δ n)}
    (hR : ∀ n m (D : PlanarMatching n m), R n m (diagram δ D) = diagram δ D.reflect) :
    ∃ τ : StableTangle δ →ₗ[K] StableTangle δ,
      (∀ n m (f : TLCat.of δ n ⟶ TLCat.of δ m), τ (stableOf f) = stableOf (R n m f)) ∧
      (∀ x y, τ (x * y) = τ y * τ x) ∧ τ 1 = 1 ∧
      (∀ x, τ ((stableStrands δ).shift x) = (stableStrands δ).shift (τ x)) ∧
      τ (stableStrands δ).cup = (stableStrands δ).cap ∧
      τ (stableStrands δ).cap = (stableStrands δ).cup := by
  have hid : ∀ k, R k k (𝟙 (TLCat.of δ k)) = 𝟙 _ := fun k => by
    rw [← diagram_id, hR, PlanarMatching.reflect_id]
  have hφ : ∀ n m (f : TLCat.of δ n ⟶ TLCat.of δ m),
      (stableOf ∘ₗ R (n + 1) (m + 1)) (tensorHom δ f (𝟙 (TLCat.of δ 1))) =
        (stableOf ∘ₗ R n m) f := fun n m f => by
    simp only [LinearMap.comp_apply, reflect_tensorHom_of_diagram hR, hid,
      stableOf_tensorHom_one]
  set τ := stableLift (fun n m => stableOf ∘ₗ R n m) hφ
  have hτ : ∀ n m (f : TLCat.of δ n ⟶ TLCat.of δ m), τ (stableOf f) = stableOf (R n m f) :=
    fun n m f => stableLift_stableOf _ _ f
  refine ⟨τ, hτ, fun x y => ?_, ?_, fun x => ?_, ?_, ?_⟩
  · induction x using stable_induction with
    | of p q g =>
      induction y using stable_induction with
      | of n m f =>
        rw [← stableOf_padRight (k := p) rfl rfl f, ← stableOf_padRight (k := m) (add_comm p m) rfl g,
          stableOf_mul, hτ, hτ, hτ, reflect_comp_of_diagram hR, stableOf_mul]
      | zero => simp
      | add a b ha hb => simp [mul_add, add_mul, ha, hb]
    | zero => simp
    | add a b ha hb => simp [mul_add, add_mul, ha, hb]
  · rw [stableTangle_one_def, hτ, hid]
  · induction x using stable_induction with
    | of n m f =>
      have h := sh_stableOf (δ := δ) 1 f
      have h' := sh_stableOf (δ := δ) 1 (R n m f)
      simp only [StrandShift.sh_succ, StrandShift.sh_zero] at h h'
      rw [h, hτ, hτ, h', reflect_tensorHom_of_diagram hR, hid]
    | zero => simp
    | add a b ha hb => simp [ha, hb]
  · exact (hτ _ _ _).trans (congrArg stableOf (hR _ _ _))
  · refine (hτ _ _ _).trans (congrArg stableOf ((hR _ _ _).trans ?_))
    rw [PlanarMatching.nestedCap, PlanarMatching.reflect_reflect]

variable {R : ∀ n m : ℕ, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ m ⟶ TLCat.of δ n)}
  (hR : ∀ n m (D : PlanarMatching n m), R n m (diagram δ D) = diagram δ D.reflect)
include hR

/-- A morphism with a comb of forks as its stable tangle reflects to the comb of merges. -/
theorem stableOf_reflect_eq_lollipopMergePath {q : Kˣ} {a s p : ℕ → ℕ} {t n m : ℕ}
    {f : TLCat.of δ n ⟶ TLCat.of δ m}
    (hf : stableOf f = (stableStrands δ).lollipopForkPath q a s p t) :
    stableOf (R n m f) = (stableStrands δ).lollipopMergePath q a s p t := by
  obtain ⟨τ, hτ, hmul, hone, hsh, hcup, hcap⟩ := exists_stableReflect hR
  rw [← hτ, hf, StrandShift.antiMap_lollipopForkPath q _ hmul hone hsh hcup hcap]

/-- The idempotents of petals are their own reflections. -/
theorem stableOf_reflect_petalIdem {q : Kˣ} (hδ : δ = -qInt q 2) :
    ∀ {g : ℕ} (a : Fin g → ℕ),
      stableOf (R _ _ (petalIdem δ a)) = stableOf (petalIdem δ a)
  | 0, a => by
    exact congrArg stableOf ((hR 0 0 (PlanarMatching.id 0)).trans
      (congrArg (diagram δ) PlanarMatching.reflect_id))
  | g + 1, a => by
    obtain ⟨τ, hτ, hmul, hone, hsh, hcup, hcap⟩ := exists_stableReflect hR
    have hjw : stableOf (R _ _ (jonesWenzl δ (a (Fin.last g))).asHom) =
        stableOf (jonesWenzl δ (a (Fin.last g))).asHom := by
      rw [← hτ, ← projection_stableStrands q hδ,
        StrandShift.antiMap_projection q _ hmul hone hsh hcup hcap]
    have hpair : ∀ {n m n' m' : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ m)
        (f' : TLCat.of δ n' ⟶ TLCat.of δ m'),
        stableOf (tensorHom δ f f') = (stableStrands δ).sh m (stableOf f') * stableOf f :=
      fun {n m n' m'} f f' => by
        rw [sh_stableOf, ← stableOf_padRight (k := n') rfl rfl f, stableOf_mul, padRight_apply,
          castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]
    have h := stableOf_reflect_petalIdem hδ (fun j => a j.castSucc)
    change stableOf (R _ _ (tensorHom δ (tensorHom δ (petalIdem δ fun j => a j.castSucc)
      (jonesWenzl δ (a (Fin.last g))).asHom) (jonesWenzl δ (a (Fin.last g))).asHom)) =
      stableOf (tensorHom δ (tensorHom δ (petalIdem δ fun j => a j.castSucc)
        (jonesWenzl δ (a (Fin.last g))).asHom) (jonesWenzl δ (a (Fin.last g))).asHom)
    rw [reflect_tensorHom_of_diagram hR, reflect_tensorHom_of_diagram hR, hpair, hpair, hpair,
      hpair, hjw, h]

end TL

end Canon

end
