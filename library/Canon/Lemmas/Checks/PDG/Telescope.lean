/-
Telescopes of sequences of p-DG modules.
-/
import Canon.Lemmas.PDG.Derived.ConeRetract
import Canon.Lemmas.PDG.Derived.QuasiIso
import Canon.Lemmas.PDG.Derived.ShortExact
import Canon.Lemmas.PDG.Derived.Sums

/-!
# Telescopes of p-DG modules

The telescope of a sequence `Y 0 → Y 1 → ⋯` of p-DG modules is the cone of the identity minus the
shift on the direct sum of the terms.

* It is contractible over the ground ring when the morphisms of the sequence are null-homotopic over
  it (`Checks.PDGResolution.isNullHomotopic_telescope`).
* The telescope of a constant sequence is quasi-isomorphic to the term
  (`Checks.PDGResolution.exists_isQuasiIso_telescope_const`).
* A short exact sequence of sequences whose first member is of the former kind gives a
  quasi-isomorphism of the telescopes of the other two
  (`Checks.PDGResolution.isQuasiIso_telescopeMap`).
-/

noncomputable section

open CategoryTheory

namespace Checks.PDGResolution

open PDG

universe u

section General

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

open scoped Classical in
/-- Morphisms out of a direct sum that agree on the summands agree. -/
theorem sum_hom_ext {ι : Type u} {Y : ι → Mod A} {Z : Mod A} {f g : Mod.sum Y ⟶ Z}
    (h : ∀ i, Mod.sumι Y i ≫ f = Mod.sumι Y i ≫ g) : f = g :=
  Mod.Hom.ext <| DirectSum.linearMap_ext A.carrier fun i => congrArg Mod.Hom.toLinearMap (h i)

/-- The direct sum of the terms of a sequence. -/
abbrev seqSum (Y : ℕ → Mod A) : Mod A :=
  Mod.sum fun n : ULift.{u} ℕ => Y n.down

/-- The inclusion of a term. -/
abbrev seqι (Y : ℕ → Mod A) (n : ℕ) : Y n ⟶ seqSum Y :=
  Mod.sumι (fun n : ULift.{u} ℕ => Y n.down) ⟨n⟩

/-- Morphisms out of the sum that agree on the terms agree. -/
theorem seqSum_hom_ext {Y : ℕ → Mod A} {Z : Mod A} {f g : seqSum Y ⟶ Z}
    (h : ∀ n, seqι Y n ≫ f = seqι Y n ≫ g) : f = g :=
  sum_hom_ext fun n => h n.down

/-- The morphism that moves each term to the next. -/
def seqShift (Y : ℕ → Mod A) (i : ∀ n, Y n ⟶ Y (n + 1)) : seqSum Y ⟶ seqSum Y :=
  Mod.sumDesc fun n => i n.down ≫ seqι Y (n.down + 1)

/-- Its restriction to a term. -/
theorem seqι_shift (Y : ℕ → Mod A) (i : ∀ n, Y n ⟶ Y (n + 1)) (n : ℕ) :
    seqι Y n ≫ seqShift Y i = i n ≫ seqι Y (n + 1) :=
  Mod.sumι_desc _ _

/-- The shift is null-homotopic over the ground ring if the morphisms of the sequence are. -/
theorem isNullHomotopic_seqShift {Y : ℕ → Mod A} {i : ∀ n, Y n ⟶ Y (n + 1)}
    (hi : ∀ n, IsNullHomotopic k (M := Y n) (N := Y (n + 1)) fun y => (i n).toLinearMap y) :
    IsNullHomotopic k (M := seqSum Y) (N := seqSum Y) fun x => (seqShift Y i).toLinearMap x :=
  IsNullHomotopic.sum (R := k) (Z := seqSum Y) (seqShift Y i).toLinearMap.toAddMonoidHom fun n =>
    ((hi n.down).comp_left (seqι Y (n.down + 1)).toLinearMap (seqι Y (n.down + 1)).map_mem
      (seqι Y (n.down + 1)).map_d).congr fun m =>
        congrArg (fun q : Y n.down ⟶ seqSum Y => q.toLinearMap m) (seqι_shift Y i n.down).symm

variable [Fact p.Prime] [CharP k p]

/-- The telescope of a sequence: the cone of the identity minus the shift. -/
abbrev telescope (Y : ℕ → Mod A) (i : ∀ n, Y n ⟶ Y (n + 1)) : Mod A :=
  Mod.cone (𝟙 (seqSum Y) - seqShift Y i)

/-- The telescope is contractible over the ground ring if the morphisms of the sequence are
null-homotopic over it. -/
theorem isNullHomotopic_telescope {Y : ℕ → Mod A} {i : ∀ n, Y n ⟶ Y (n + 1)}
    (hi : ∀ n, IsNullHomotopic k (M := Y n) (N := Y (n + 1)) fun y => (i n).toLinearMap y) :
    IsNullHomotopic k (M := telescope Y i) (N := telescope Y i) fun x => x := by
  have h := (isNullHomotopic_seqShift hi).neg
  refine (isQuasiIso_iff_cone _).1 ⟨LinearMap.id, fun _ _ hx => hx, fun _ => rfl,
    h.congr fun x => ?_, h.congr fun x => ?_⟩
  · exact (sub_sub_cancel_left x _).symm
  · exact (sub_sub_cancel_left x _).symm

/-- The telescope of a constant sequence is quasi-isomorphic to the term, by a morphism that is the
identity on each copy of it. -/
theorem exists_isQuasiIso_telescope_const (M : Mod A) :
    ∃ φ : telescope (fun _ => M) (fun _ => 𝟙 M) ⟶ M, IsQuasiIso φ ∧
      ∀ n, seqι (fun _ => M) n ≫ Mod.coneIncl _ ≫ φ = 𝟙 M := by
  let Y : ℕ → Mod A := fun _ => M
  let ι : seqSum Y ⟶ seqSum Y := 𝟙 _ - seqShift Y fun _ => 𝟙 M
  let v : seqSum Y ⟶ M := Mod.sumDesc fun _ => 𝟙 M
  let r : seqSum Y ⟶ seqSum Y := Mod.sumDesc fun n => -∑ m ∈ Finset.range n.down, seqι Y m
  have hv : ∀ n, seqι Y n ≫ v = 𝟙 M := fun n => Mod.sumι_desc _ _
  have hr : ∀ n, seqι Y n ≫ r = -∑ m ∈ Finset.range n, seqι Y m := fun n => Mod.sumι_desc _ _
  have hι : ∀ n, seqι Y n ≫ ι = seqι Y n - seqι Y (n + 1) := fun n => by
    rw [Preadditive.comp_sub, Category.comp_id, seqι_shift, Category.id_comp]
  have h₁ : ι ≫ r = 𝟙 _ := seqSum_hom_ext fun n => by
    rw [← Category.assoc, hι, Preadditive.sub_comp, hr, hr, Finset.sum_range_succ, Category.comp_id]
    abel
  have h₂ : r ≫ ι + v ≫ seqι Y 0 = 𝟙 _ := seqSum_hom_ext fun n => by
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hr, hv, Preadditive.neg_comp,
      Preadditive.sum_comp, Category.id_comp, Category.comp_id]
    simp only [hι]
    rw [Finset.sum_range_sub']
    abel
  obtain ⟨φ, hφ, hq⟩ := Mod.exists_isQuasiIso_of_split (ι := ι) (v := v) (r := Mod.Hom.base r)
    (σ := Mod.Hom.base (seqι Y 0)) r.map_mem (seqι Y 0).map_mem
    (fun x => congrArg (fun q : seqSum Y ⟶ seqSum Y => q.toLinearMap x) h₁)
    (fun m => congrArg (fun q : M ⟶ M => q.toLinearMap m) (hv 0))
    (fun x => congrArg (fun q : seqSum Y ⟶ seqSum Y => q.toLinearMap x) h₂)
  exact ⟨φ, hq, fun n => (congrArg (seqι Y n ≫ ·) hφ).trans (hv n)⟩

/-- The morphism of telescopes of a morphism of sequences. -/
def telescopeMap {Y Z : ℕ → Mod A} {i : ∀ n, Y n ⟶ Y (n + 1)} {j : ∀ n, Z n ⟶ Z (n + 1)}
    (g : ∀ n, Y n ⟶ Z n) (h : ∀ n, i n ≫ g (n + 1) = g n ≫ j n) : telescope Y i ⟶ telescope Z j :=
  Mod.coneMap (Mod.sumMap fun n => g n.down) (Mod.sumMap fun n => g n.down) <|
    seqSum_hom_ext fun n => by
      have hg : ∀ n, seqι Y n ≫ Mod.sumMap (fun n : ULift.{u} ℕ => g n.down) = g n ≫ seqι Z n :=
        fun n => Mod.sumι_desc _ _
      rw [← Category.assoc, hg, Preadditive.comp_sub, Category.comp_id, Category.assoc, seqι_shift,
        Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, hg,
        ← Category.assoc (seqι Y n), seqι_shift, Category.assoc, hg, ← Category.assoc,
        ← Category.assoc, h]

end General

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

open scoped Classical in
omit [Fact p.Prime] [CharP k p] in
/-- The components of the image under a sum of morphisms. -/
theorem sumMap_apply {ι : Type u} {Y Z : ι → Mod A} (f : ∀ i, Y i ⟶ Z i)
    (x : (Mod.sum Y).carrier) (i : ι) :
    (Mod.sumMap f).toLinearMap x i = (f i).toLinearMap (x i) := by
  have h : (Mod.sumMap f).toLinearMap = DirectSum.lmap fun i => (f i).toLinearMap :=
    DirectSum.linearMap_ext A.carrier fun i =>
      (congrArg Mod.Hom.toLinearMap (Mod.sumι_desc (fun i => f i ≫ Mod.sumι Z i) i)).trans
        (LinearMap.ext fun y => by rw [LinearMap.comp_apply, DirectSum.lmap_lof]; rfl)
  rw [h]
  rfl

/-- In a short exact sequence of sequences of p-DG modules over a field whose first member has
morphisms null-homotopic over the field, the telescopes of the other two are quasi-isomorphic. -/
theorem isQuasiIso_telescopeMap {K P Q : ℕ → Mod A} {a : ∀ n, K n ⟶ K (n + 1)}
    {b : ∀ n, P n ⟶ P (n + 1)} {c : ∀ n, Q n ⟶ Q (n + 1)} {κ : ∀ n, K n ⟶ P n}
    {f : ∀ n, P n ⟶ Q n} (hκ : ∀ n, a n ≫ κ (n + 1) = κ n ≫ b n)
    (hf : ∀ n, b n ≫ f (n + 1) = f n ≫ c n)
    (hinj : ∀ n, Function.Injective (κ n).toLinearMap)
    (hsurj : ∀ n, Function.Surjective (f n).toLinearMap)
    (hex : ∀ n y, (f n).toLinearMap y = 0 ↔ ∃ x, (κ n).toLinearMap x = y)
    (ha : ∀ n, IsNullHomotopic k (M := K n) (N := K (n + 1)) fun y => (a n).toLinearMap y) :
    IsQuasiIso (telescopeMap f hf) := by
  choose r σ hr hσ hrκ hfσ hsum using fun n =>
    Mod.exists_graded_splitting (hinj n) (hsurj n) (hex n)
  let R : (seqSum P).carrier →ₗ[k] (seqSum K).carrier := DirectSum.lmap fun n => r n.down
  let S : (seqSum Q).carrier →ₗ[k] (seqSum P).carrier := DirectSum.lmap fun n => σ n.down
  have hR : ∀ i, ∀ y ∈ (seqSum P).grading i, R y ∈ (seqSum K).grading i := fun i y hy =>
    (Mod.mem_sumGrading _).2 fun n => hr n.down i _ ((Mod.mem_sumGrading _).1 hy n)
  have hS : ∀ i, ∀ y ∈ (seqSum Q).grading i, S y ∈ (seqSum P).grading i := fun i y hy =>
    (Mod.mem_sumGrading _).2 fun n => hσ n.down i _ ((Mod.mem_sumGrading _).1 hy n)
  let κ' : seqSum K ⟶ seqSum P := Mod.sumMap fun n => κ n.down
  let f' : seqSum P ⟶ seqSum Q := Mod.sumMap fun n => f n.down
  have h₁ : ∀ x, R (κ'.toLinearMap x) = x := fun x => DFinsupp.ext fun n =>
    (congrArg (r n.down) (sumMap_apply _ x n)).trans (hrκ n.down (x n))
  have h₂ : ∀ x, f'.toLinearMap (S x) = x := fun x => DFinsupp.ext fun n =>
    (sumMap_apply _ (S x) n).trans (hfσ n.down (x n))
  have h₃ : ∀ x, κ'.toLinearMap (R x) + S (f'.toLinearMap x) = x := fun x => DFinsupp.ext fun n =>
    (congrArg₂ (· + ·) (sumMap_apply (fun n => κ n.down) (R x) n)
      (congrArg (σ n.down) (sumMap_apply (fun n => f n.down) x n))).trans (hsum n.down (x n))
  refine isQuasiIso_splitEpi (ι := telescopeMap κ hκ) (v := telescopeMap f hf)
    (r := R.prodMap (R.compLeft (Fin (p - 1)))) (σ := S.prodMap (S.compLeft (Fin (p - 1))))
    (fun i y hy => Submodule.mem_prod.2 ⟨hR i _ (Submodule.mem_prod.1 hy).1, Submodule.mem_pi.2
      fun j hj => hR _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hy).2 j hj)⟩)
    (fun i y hy => Submodule.mem_prod.2 ⟨hS i _ (Submodule.mem_prod.1 hy).1, Submodule.mem_pi.2
      fun j hj => hS _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hy).2 j hj)⟩)
    (fun x => Prod.ext (h₁ x.1) (funext fun j => h₁ (x.2 j)))
    (fun x => Prod.ext (h₂ x.1) (funext fun j => h₂ (x.2 j)))
    (fun x => Prod.ext (h₃ x.1) (funext fun j => h₃ (x.2 j))) (isNullHomotopic_telescope ha)

end Field

end Checks.PDGResolution
