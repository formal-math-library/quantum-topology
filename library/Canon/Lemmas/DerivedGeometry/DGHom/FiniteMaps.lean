/-
Maps out of semifree modules on finitely many generators into bounded modules.
-/
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGHom.Obstruction
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCell
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Vanishing and finiteness of maps out of finite semifree modules

Over a connective algebra a map of degree `n` out of a semifree module is null-homotopic when the
target has no homology in the degrees of the generators shifted by `n`.  So maps out of a retract
of a finite semifree module into a module with bounded homology vanish in large degrees of either
sign.  When `H₀` is Noetherian and the target has finitely generated homology they are finitely
generated in each degree: a generator of largest rank contributes a quotient of the homology of
the target.

## Main results

* `DerivedGeometry.SemifreeModule.homHomology_eq_zero_of_homologyVanishes`: vanishing.
* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.exists_homHomology_eq_zero`: boundedness.
* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.finite_homHomology`: finiteness.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

open DGModule

namespace DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {L M N : DGModule R.obj}

/-- Composition before a cycle of degree zero, on classes of maps of one degree. -/
noncomputable def precompClass (c : homCycles L M 0) (n : ℤ) :
    homHomology M N n →ₗ[CommDGAlgCat.zeroHomology R] homHomology L N n where
  toFun y := homComp (zero_add n) y (homClass c)
  map_add' y y' := by simp
  map_smul' a y := by
    obtain ⟨a, rfl⟩ : ∃ b, CommDGAlgCat.toZeroHomology R b = a := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    rfl

/-- Composition before two maps whose composite is homotopic to the identity is the identity. -/
theorem precompClass_precompClass {i : homCycles L M 0} {r : homCycles M L 0}
    (h : AddMonoidHom.id _ - r.1.comp i.1 ∈ homBoundaries L L 0) (n : ℤ) (y : homHomology L N n) :
    precompClass i n (precompClass r n y) = y := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  change homClass _ = homClass y
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
  have e : y.1 - (y.1.comp r.1).comp i.1 = y.1.comp (AddMonoidHom.id _ - r.1.comp i.1) := by
    rw [AddMonoidHom.comp_sub, AddMonoidHom.comp_id, AddMonoidHom.comp_assoc]
  refine AddSubgroup.mem_addSubgroupOf.2 ?_
  show y.1 - (y.1.comp r.1).comp i.1 ∈ homBoundaries L N n
  rw [e]
  exact comp_boundary_right (zero_add n) y.2 h

/-- A map with a left inverse up to homotopy gives an injection on classes of maps. -/
theorem injective_precompClass {i : homCycles L M 0} {r : homCycles M L 0}
    (h : AddMonoidHom.id _ - r.1.comp i.1 ∈ homBoundaries L L 0) (n : ℤ) :
    Function.Injective (precompClass (N := N) r n) :=
  Function.LeftInverse.injective (g := precompClass i n) (precompClass_precompClass h n)

end DGModule

namespace SemifreeModule

section Vanishing

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {F : SemifreeModule A} {W : DGModule A}
  {n : ℤ}

/-- The extension of zero values is zero. -/
theorem extendDeg_eq_zero {v : F.basis → W.carrier} (x : F.basis →₀ A.carrier)
    (h : ∀ j, x j ≠ 0 → v j = 0) : F.extendDeg n v x = 0 := by
  refine (extendDeg_congr n (v' := fun _ => 0) x h).trans ?_
  refine (apply_congr (extendDeg_mem n fun _ => zero_mem _) (zero_mem _) x fun j _ => ?_).trans rfl
  rw [extendDeg_gen]
  rfl

/-- **Vanishing.** Over a connective algebra a map of degree `n` out of a semifree module bounded
below is null-homotopic when the target has no homology in the degrees of the generators shifted
by `n`. -/
theorem homHomology_eq_zero_of_homologyVanishes (hA : ∀ e < 0, A.deg e = ⊥) {a : ℤ}
    (hlow : ∀ i, a ≤ F.degree i) (hW : ∀ i, W.HomologyVanishes (F.degree i + n))
    (x : homHomology F.toDGModule W n) : x = 0 := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hq : ∀ q, a - 1 < q → F.LiftsCocycles W n q := fun q _ φ hφ hφ' _ =>
    ⟨0, fun _ _ => zero_mem _, fun _ _ => rfl, fun i hi => by
      rw [show F.extendDeg 0 0 (F.differential i) = (0 : W.carrier) from
        extendDeg_eq_zero _ fun _ _ => rfl, sub_zero, ← hi]
      exact hW i (hi ▸ hφ i hi)⟩
  obtain ⟨h, hh, hd, -⟩ := exists_homD_eq (a := f) hA hq (h₀ := 0) (zero_mem _)
    fun i hi => absurd (hlow i) (by omega)
  exact (homClass_eq_zero_iff f).2 ⟨h, hh, hd⟩

/-- Maps of degree `n` out of generators of degree at least `a` into homology bounded above by `b`
vanish for `b - a < n`. -/
theorem homHomology_eq_zero_of_sub_lt (hA : ∀ e < 0, A.deg e = ⊥) {a b : ℤ}
    (hlow : ∀ i, a ≤ F.degree i) (hW : ∀ m, b < m → W.HomologyVanishes m) (hn : b - a < n)
    (x : homHomology F.toDGModule W n) : x = 0 :=
  homHomology_eq_zero_of_homologyVanishes hA hlow
    (fun i => hW _ (by have := hlow i; omega)) x

end Vanishing

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {P : SemifreeModule R.obj}
  {W : DGModule R.obj} {n : ℤ}

/-- Maps out of finitely many generators into bounded homology vanish in large degrees. -/
theorem exists_homHomology_eq_zero_of_finite (hR : ∀ e < 0, R.obj.deg e = ⊥) [Finite P.basis]
    {a b : ℤ} (hW : ∀ m, m < a ∨ b < m → W.HomologyVanishes m) :
    ∃ N : ℤ, ∀ n, N < |n| → ∀ x : homHomology P.toDGModule W n, x = 0 := by
  obtain ⟨l, hl⟩ := (Set.finite_range P.degree).bddBelow
  obtain ⟨u, hu⟩ := (Set.finite_range P.degree).bddAbove
  refine ⟨max (b - l) (u - a), fun n hn x => homHomology_eq_zero_of_homologyVanishes hR
    (fun i => hl ⟨i, rfl⟩) (fun i => hW _ ?_) x⟩
  have := hl ⟨i, rfl⟩
  have := hu ⟨i, rfl⟩
  rcases abs_cases n with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- **Boundedness.** Maps out of a retract up to homotopy of a finite semifree module into bounded
homology vanish in large degrees. -/
theorem IsRetractOfFinite.exists_homHomology_eq_zero {Q : SemifreeModule R.obj}
    (hQ : Q.IsRetractOfFinite) (hR : ∀ e < 0, R.obj.deg e = ⊥) {a b : ℤ}
    (hW : ∀ m, m < a ∨ b < m → W.HomologyVanishes m) :
    ∃ N : ℤ, ∀ n, N < |n| → ∀ x : homHomology Q.toDGModule W n, x = 0 := by
  obtain ⟨P, hP, i, hi, r, hr, hir⟩ := hQ
  obtain ⟨N, hN⟩ := exists_homHomology_eq_zero_of_finite (P := P) hR hW
  exact ⟨N, fun n hn x => injective_precompClass (i := ⟨i, hi⟩) (r := ⟨r, hr⟩) hir n
    ((hN n hn _).trans (map_zero _).symm)⟩

section Finiteness

open Classical in
/-- The map with one given value on a generator that occurs in no differential. -/
noncomputable def singleValue (i₀ : P.basis) (h₀ : ∀ i, P.differential i i₀ = 0) (n : ℤ) :
    W.cycles (P.degree i₀ + n) →+ homHomology P.toDGModule W n :=
  have hmem : ∀ v : W.cycles (P.degree i₀ + n),
      P.extendDeg n (Pi.single i₀ v.1) ∈ homCycles P.toDGModule W n := fun v => by
    have hG := extendDeg_mem (F := P) (V := W) n (v := Pi.single i₀ v.1) fun i => by
      rcases eq_or_ne i i₀ with rfl | h
      · simpa using v.2.1
      · simp [h]
    refine ⟨hG, AddMonoidHom.ext fun x => ?_⟩
    refine (apply_congr (homD_mem _ _ hG) (zero_mem _) x fun i _ => ?_).trans rfl
    rw [homD_apply, P.d_gen, extendDeg_gen, extendDeg_eq_zero (F := P) _ fun j hj => by
      rw [Pi.single_eq_of_ne fun (e : j = i₀) => hj (e ▸ h₀ i)], smul_zero, sub_zero]
    rcases eq_or_ne i i₀ with rfl | h
    · simpa using v.2.2
    · simp [h]
  AddMonoidHom.mk' (fun v => homClass ⟨_, hmem v⟩) fun v w => congrArg homClass <| Subtype.ext <|
    AddMonoidHom.ext fun x => apply_congr (hmem (v + w)).1 (add_mem (hmem v).1 (hmem w).1) x
      fun i _ => by
        rw [AddMonoidHom.add_apply, extendDeg_gen, extendDeg_gen, extendDeg_gen,
          AddSubgroup.coe_add, Pi.single_add, Pi.add_apply]

theorem singleValue_smul (i₀ : P.basis) (h₀ : ∀ i, P.differential i i₀ = 0)
    (c : CommDGAlgCat.zeroCycles R) (v : W.cycles (P.degree i₀ + n))
    (hcv : c.1 • v.1 ∈ W.cycles (P.degree i₀ + n)) :
    singleValue i₀ h₀ n ⟨c.1 • v.1, hcv⟩ =
      CommDGAlgCat.toZeroHomology R c • singleValue i₀ h₀ n v := by
  classical
  refine (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))).trans
    (mk_smul_homClass P.toDGModule W n c _).symm
  refine apply_congr (extendDeg_mem n fun i => ?_)
    (comp_mem_homCycles (add_zero n) (scalarCycle W c).2 (Subtype.property _)).1 x fun i _ => ?_
  · rcases eq_or_ne i i₀ with rfl | h
    · simpa using hcv.1
    · simp [h]
  · rw [AddMonoidHom.comp_apply, extendDeg_gen, extendDeg_gen]
    show _ = c.1 • (Pi.single i₀ v.1 : P.basis → W.carrier) i
    rcases eq_or_ne i i₀ with rfl | h <;> simp [*]

theorem singleValue_eq_zero (i₀ : P.basis) (h₀ : ∀ i, P.differential i i₀ = 0)
    (v : W.cycles (P.degree i₀ + n)) (hv : v.1 ∈ W.boundaries (P.degree i₀ + n)) :
    singleValue i₀ h₀ n v = 0 := by
  classical
  obtain ⟨w, hw, hwv⟩ := hv
  have hw' : ∀ i, (Pi.single i₀ w : P.basis → W.carrier) i ∈ W.deg (P.degree i + (n + 1)) :=
    fun i => by
      rcases eq_or_ne i i₀ with rfl | h
      · simpa [add_assoc] using hw
      · simp [h]
  refine (homClass_eq_zero_iff _).2 ⟨_, extendDeg_mem (n + 1) hw', AddMonoidHom.ext fun x => ?_⟩
  have hm := homD_mem _ _ (extendDeg_mem (F := P) (V := W) (n + 1) hw')
  rw [add_sub_cancel_right] at hm
  refine apply_congr hm (extendDeg_mem n fun i => ?_) x fun i _ => ?_
  · rcases eq_or_ne i i₀ with rfl | h
    · simpa using v.2.1
    · simp [h]
  · rw [homD_apply, P.d_gen, extendDeg_gen, extendDeg_gen,
      extendDeg_eq_zero (F := P) _ fun j hj => by
        rw [Pi.single_eq_of_ne fun (e : j = i₀) => hj (e ▸ h₀ i)], smul_zero, sub_zero]
    rcases eq_or_ne i i₀ with rfl | h
    · simpa using hwv
    · simp [h]

/-- A class of maps that vanishes off a generator that occurs in no differential is given by a
cycle at it. -/
theorem mem_range_singleValue (i₀ : P.basis) (h₀ : ∀ i, P.differential i i₀ = 0)
    (hS : P.IsCellClosed {i₀}ᶜ) (y : homHomology P.toDGModule W n)
    (hy : precompClass (toHomCycle (cellIncl hS)) n y = 0) :
    ∃ v, singleValue i₀ h₀ n v = y := by
  classical
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨g, hg, hgd⟩ := (homClass_eq_zero_iff _).1 hy
  let w : P.basis → W.carrier := fun i =>
    if h : i ≠ i₀ then g ((P.cellSub _ hS).gen (⟨i, h⟩ : ({i₀}ᶜ : Set P.basis))).val else 0
  have hw : ∀ i, w i ∈ W.deg (P.degree i + (n + 1)) := fun i => by
    dsimp only [w]
    split
    next h => exact hg.1 ((P.cellSub _ hS).gen (⟨i, h⟩ : ({i₀}ᶜ : Set P.basis))).mem
    next => exact zero_mem _
  let G := P.extendDeg (n + 1) w
  have hG : G ∈ gradedHom P.toDGModule W (n + 1) := extendDeg_mem _ hw
  have hDG : homD P.toDGModule W (n + 1) G ∈ homCycles P.toDGModule W n :=
    homBoundaries_le_homCycles n ⟨G, hG, rfl⟩
  let f' : homCycles P.toDGModule W n := f - ⟨_, hDG⟩
  let ι := toHomCycle (cellIncl hS)
  have hι : ∀ j : ({i₀}ᶜ : Set P.basis),
      ι.1 ((P.cellSub _ hS).gen j).val = (P.gen j.1).val := fun j => by
    exact ((cellIncl_apply hS _).trans Finsupp.mapDomain_single)
  have hGι : G.comp ι.1 = g := AddMonoidHom.ext fun x => apply_congr
    (by simpa using comp_mem_gradedHom hG ι.2.1) hg x fun j _ => by
      rw [AddMonoidHom.comp_apply, hι j, extendDeg_gen]
      exact dif_pos j.2
  have hf' : ∀ i, i ≠ i₀ → f'.1 (P.gen i).val = 0 := fun i hi => by
    let j : ({i₀}ᶜ : Set P.basis) := ⟨i, hi⟩
    have h : f.1 (ι.1 ((P.cellSub _ hS).gen j).val) =
        homD P.toDGModule W (n + 1) G (ι.1 ((P.cellSub _ hS).gen j).val) := by
      refine (DFunLike.congr_fun hgd ((P.cellSub _ hS).gen j).val).symm.trans ?_
      rw [← hGι]
      simp only [homD_apply, AddMonoidHom.comp_apply, homCycles_zero_d ι]
    rw [hι j] at h
    exact sub_eq_zero.2 h
  have hcyc : f'.1 (P.gen i₀).val ∈ W.cycles (P.degree i₀ + n) := by
    refine ⟨f'.2.1.1 (P.gen i₀).mem, ?_⟩
    change W.d (f'.1 (P.gen i₀).val) = 0
    have e := DFunLike.congr_fun (show homD P.toDGModule W n f'.1 = 0 from f'.2.2) (P.gen i₀).val
    rw [homD_apply, AddMonoidHom.zero_apply, sub_eq_zero] at e
    rw [e, P.d_gen]
    refine (congrArg (_ • ·) ?_).trans (smul_zero _)
    refine (apply_congr f'.2.1 (zero_mem _) _ fun j hj => ?_).trans rfl
    exact hf' j fun e => hj (e ▸ h₀ i₀)
  refine ⟨⟨_, hcyc⟩, ?_⟩
  have hsame : homClass f' = homClass f := by
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    refine ⟨-G, neg_mem hG, ?_⟩
    simp [f']
  refine Eq.trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))) hsame
  refine apply_congr (extendDeg_mem n fun i => ?_) f'.2.1 x fun i _ => ?_
  · rcases eq_or_ne i i₀ with rfl | h
    · simpa using hcyc.1
    · simp [h]
  · rw [extendDeg_gen]
    rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simp [h, hf' i h]

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R)] (hW : ∀ m, W.HasFiniteHomology m)
include hW

/-- **Finiteness.** Over Noetherian `H₀`, maps out of finitely many generators into finitely
generated homology are finitely generated. -/
theorem finite_homHomology_of_finite [Finite P.basis] (n : ℤ) :
    Module.Finite (CommDGAlgCat.zeroHomology R) (homHomology P.toDGModule W n) := by
  classical
  induction hc : Nat.card P.basis generalizing P with
  | zero =>
    have : IsEmpty P.basis :=
      (Nat.card_eq_zero.1 hc).resolve_right (not_infinite_iff_finite.2 ‹Finite P.basis›)
    have : Subsingleton (homHomology P.toDGModule W n) := subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
      exact (apply_congr f.2.1 (zero_mem _) x fun j _ => isEmptyElim j).trans rfl
    infer_instance
  | succ c ih =>
    have : Nonempty P.basis := (Nat.card_pos_iff.1 (by omega)).1
    obtain ⟨i₀, hmax⟩ := Finite.exists_max P.rank
    have h₀ : ∀ i, P.differential i i₀ = 0 := fun i => by
      by_contra h
      exact absurd (P.rank_lt i i₀ h) (not_lt.2 (hmax i))
    have hS : P.IsCellClosed {i₀}ᶜ := fun i j _ h (e : j = i₀) => h (e ▸ h₀ i)
    have : Finite (P.cellSub _ hS).basis := inferInstanceAs (Finite ({i₀}ᶜ : Set P.basis))
    have := ih (P := P.cellSub _ hS) (by
      change ({i₀}ᶜ : Set P.basis).ncard = c
      rw [Set.ncard_compl, Set.ncard_singleton, hc]
      rfl)
    let π := precompClass (N := W) (toHomCycle (cellIncl hS)) n
    obtain ⟨s, hs, hsp⟩ := hW (P.degree i₀ + n)
    let t : Set (homHomology P.toDGModule W n) :=
      Set.range fun x : s => singleValue i₀ h₀ n ⟨x.1, hs x.2⟩
    have hker : LinearMap.ker π ≤ Submodule.span (CommDGAlgCat.zeroHomology R) t := fun y hy => by
      obtain ⟨v, rfl⟩ := mem_range_singleValue i₀ h₀ hS y hy
      obtain ⟨x, hx, z, hz, hxz⟩ := AddSubgroup.mem_sup.1 (hsp v.2)
      have hx' : ∀ x, x ∈ AddSubgroup.closure
          {y | ∃ a ∈ R.obj.deg 0, R.obj.d a = 0 ∧ ∃ x ∈ s, a • x = y} →
          ∃ hx : x ∈ W.cycles (P.degree i₀ + n),
            singleValue i₀ h₀ n ⟨x, hx⟩ ∈ Submodule.span (CommDGAlgCat.zeroHomology R) t := by
        intro x hx
        induction hx using AddSubgroup.closure_induction with
        | mem x hx =>
          obtain ⟨a, ha, hda, x, hxs, rfl⟩ := hx
          have hax : a • x ∈ W.cycles (P.degree i₀ + n) :=
            ⟨by simpa using W.smul_mem ha (hs hxs).1, by
              show W.d (a • x) = 0
              simp [W.d_smul x ha, hda, show W.d x = 0 from (hs hxs).2]⟩
          refine ⟨hax, ?_⟩
          rw [singleValue_smul i₀ h₀ ⟨a, ha, hda⟩ ⟨x, hs hxs⟩ hax]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hxs⟩, rfl⟩)
        | zero =>
          refine ⟨zero_mem _, ?_⟩
          rw [show (⟨0, _⟩ : W.cycles (P.degree i₀ + n)) = 0 from rfl, map_zero]
          exact zero_mem _
        | add x y _ _ hx hy =>
          obtain ⟨hx, hx'⟩ := hx
          obtain ⟨hy, hy'⟩ := hy
          refine ⟨add_mem hx hy, ?_⟩
          rw [show (⟨x + y, _⟩ : W.cycles (P.degree i₀ + n)) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
          exact add_mem hx' hy'
        | neg x _ hx =>
          obtain ⟨hx, hx'⟩ := hx
          refine ⟨neg_mem hx, ?_⟩
          rw [show (⟨-x, _⟩ : W.cycles (P.degree i₀ + n)) = -⟨x, hx⟩ from rfl, map_neg]
          exact neg_mem hx'
      obtain ⟨hx, hxm⟩ := hx' x hx
      rw [show v = ⟨x, hx⟩ + ⟨z, W.boundaries_le_cycles _ hz⟩ from Subtype.ext hxz.symm, map_add,
        singleValue_eq_zero i₀ h₀ ⟨z, W.boundaries_le_cycles _ hz⟩ hz, add_zero]
      exact hxm
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker π (IsNoetherian.noetherian _) ?_⟩
    exact Submodule.FG.of_le (Submodule.fg_span (Set.finite_range _)) (inf_le_right.trans hker)

omit hW

/-- **Finiteness for retracts.** -/
theorem IsRetractOfFinite.finite_homHomology {Q : SemifreeModule R.obj}
    (hQ : Q.IsRetractOfFinite) (hW : ∀ m, W.HasFiniteHomology m) (n : ℤ) :
    Module.Finite (CommDGAlgCat.zeroHomology R) (homHomology Q.toDGModule W n) := by
  obtain ⟨P, hP, i, hi, r, hr, hir⟩ := hQ
  have := finite_homHomology_of_finite (P := P) hW n
  exact Module.Finite.of_injective (precompClass (⟨r, hr⟩ : homCycles _ _ 0) n)
    (injective_precompClass (i := ⟨i, hi⟩) hir n)

end Finiteness

end SemifreeModule

end DerivedGeometry
