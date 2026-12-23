/-
A prepared system cut down to a convex set.
-/
import Canon.Lemmas.CubeComplex.Filling.System
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Restriction to a convex set

A subgroup acting cofinitely on a convex set of vertices of a prepared system again has a
prepared system: the vertices of the set, the hyperplanes cutting it and the cores meeting it.
The deep families restrict to deep families.

## Main results

* `CubeComplex.HalfspaceSystem.restrict`: the system on a convex set.
* `CubeComplex.HalfspaceSystem.exists_finite_inter`: common cofiniteness.
* `CubeComplex.Filling.Setting.IsPrepared.restrict`, `IsDeep.restrict`: the restricted setting.
-/

open MulAction

universe u

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} (X : HalfspaceSystem V P)

/-- The system on a convex set, with a set of hyperplanes containing all that cut it. -/
def restrict {Z : Set V} (hZ : X.IsConvex Z) {Q : Set P}
    (hQ : ∀ p, ∀ v ∈ Z, ∀ w ∈ Z, X.side p v ≠ X.side p w → p ∈ Q) : HalfspaceSystem Z Q where
  side p v := X.side p.1 v.1
  ext_side v w h := Subtype.ext <| X.ext_side _ _ fun p =>
    by_contra fun hp => hp (h ⟨p, hQ p v v.2 w w.2 hp⟩)
  finite_separating v w :=
    (X.finite_separating v.1 w.1).preimage Subtype.val_injective.injOn
  exists_step v w hvw := by
    obtain ⟨u, p, hp, hu⟩ := X.exists_step v.1 w.1 fun h => hvw (Subtype.ext h)
    refine ⟨⟨u, hZ v v.2 w w.2 u fun q hq => ?_⟩, ⟨p, hQ p v v.2 w w.2 hp⟩, hp, fun q => ?_⟩
    · exact by_contra fun hne => hp ((hu q).1 (Ne.symm hne) ▸ hq)
    · exact (hu q.1).trans (Subtype.ext_iff (a2 := (⟨p, hQ p v v.2 w w.2 hp⟩ : Q))).symm
  exists_square u v w p q hp hq hcr := by
    have lift : ∀ {a b : Z} {r : Q}, (∀ s : Q, X.side s.1 a.1 ≠ X.side s.1 b.1 ↔ s = r) →
        X.Step a.1 r.1 b.1 := fun {a b r} h s =>
      ⟨fun hs => congrArg Subtype.val ((h ⟨s, hQ s a a.2 b b.2 hs⟩).1 hs),
        fun hs => hs ▸ (h r).2 rfl⟩
    have hpq : X.Crosses p.1 q.1 := fun a b => by
      obtain ⟨x, hx⟩ := hcr a b
      exact ⟨x.1, hx⟩
    obtain ⟨x, hx, hx'⟩ := exists_step_square (lift hp) (lift hq) hpq
    refine ⟨⟨x, hZ u u.2 w w.2 x fun r hr => ?_⟩, fun r => (hx r.1).trans Subtype.ext_iff.symm⟩
    by_cases hr' : r = q.1
    · subst hr'
      exact absurd (((lift hp).side_eq hpq.ne.symm).symm.trans hr) (lift hq).side_ne
    · exact (hx.side_eq hr').symm

variable {X} {Z : Set V} {hZ : X.IsConvex Z} {Q : Set P}
  {hQ : ∀ p, ∀ v ∈ Z, ∀ w ∈ Z, X.side p v ≠ X.side p w → p ∈ Q}

/-- A step of the restricted system is a step. -/
theorem step_restrict_iff {v w : Z} {p : Q} :
    (X.restrict hZ hQ).Step v p w ↔ X.Step v.1 p.1 w.1 :=
  ⟨fun h s => ⟨fun hs => congrArg Subtype.val ((h ⟨s, hQ s v v.2 w w.2 hs⟩).1 hs),
      fun hs => hs ▸ (h p).2 rfl⟩,
    fun h s => (h s.1).trans Subtype.ext_iff.symm⟩

/-- Distances in the restricted system are those of the system. -/
theorem dist_restrict (v w : Z) :
    (X.restrict hZ hQ).graph.dist v w = X.graph.dist v.1 w.1 := by
  rw [dist_eq_ncard, dist_eq_ncard,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine congrArg _ (Set.ext fun p => ?_)
  exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun hp => ⟨⟨p, hQ p v v.2 w w.2 hp⟩, hp, rfl⟩⟩

/-- The gate in the restricted system onto a set meeting it is the gate. -/
theorem isGate_of_restrict {C : Set V} (hC : X.IsConvex C) (hne : (C ∩ Z).Nonempty) {v g : Z}
    (h : (X.restrict hZ hQ).IsGate (Subtype.val ⁻¹' C) v g) : X.IsGate C v.1 g.1 := by
  obtain ⟨a, ha⟩ := hC.exists_isGate ⟨hne.some, hne.some_mem.1⟩ v.1
  have haZ : a ∈ Z := ha.mem_of_mem hZ v.2 hne.some_mem.1 hne.some_mem.2
  have : g = ⟨a, haZ⟩ := h.unique ⟨ha.1, fun p hp c hc => ha.2 p.1 hp c.1 hc⟩
  exact this ▸ ha

variable {G : Type*} [Group G] [MulAction G V]

/-- Two sets cofinite under subgroups of a free action have their intersection cofinite under
the common subgroup. -/
theorem exists_finite_inter (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) {A B : Set V}
    {P₁ P₂ : Subgroup G} (hA : ∃ F : Set V, F.Finite ∧ ∀ v ∈ A, ∃ g ∈ P₁, g • v ∈ F)
    (hB : ∃ F : Set V, F.Finite ∧ ∀ v ∈ B, ∃ g ∈ P₂, g • v ∈ F) :
    ∃ F : Set V, F.Finite ∧ F ⊆ A ∩ B ∧ ∀ v ∈ A ∩ B, ∃ g ∈ P₁ ⊓ P₂, g • v ∈ F := by
  classical
  obtain ⟨F₁, hF₁, hA⟩ := hA
  obtain ⟨F₂, hF₂, hB⟩ := hB
  let W : V × V → Set V := fun f =>
    {v | v ∈ A ∩ B ∧ (∃ g ∈ P₁, g • v = f.1) ∧ ∃ g ∈ P₂, g • v = f.2}
  let pick : {f : V × V // (W f).Nonempty} → V := fun f => f.2.some
  have : Finite {f : V × V // f.1 ∈ F₁ ∧ f.2 ∈ F₂} :=
    Set.finite_coe_iff.2 ((hF₁.prod hF₂).subset fun f hf => ⟨hf.1, hf.2⟩)
  refine ⟨pick '' {f | f.1.1 ∈ F₁ ∧ f.1.2 ∈ F₂}, ?_, ?_, fun v hv => ?_⟩
  · exact (((hF₁.prod hF₂).preimage Subtype.val_injective.injOn).subset
      fun f hf => ⟨hf.1, hf.2⟩).image _
  · rintro - ⟨f, -, rfl⟩
    exact f.2.some_mem.1
  · obtain ⟨g₁, hg₁, hv₁⟩ := hA v hv.1
    obtain ⟨g₂, hg₂, hv₂⟩ := hB v hv.2
    have hne : (W (g₁ • v, g₂ • v)).Nonempty := ⟨v, hv, ⟨g₁, hg₁, rfl⟩, g₂, hg₂, rfl⟩
    obtain ⟨-, ⟨a, ha, hav⟩, b, hb, hbv⟩ := hne.some_mem
    have hab : a⁻¹ * g₁ = b⁻¹ * g₂ := by
      refine inv_mul_eq_one.1 (hfree _ v ?_)
      rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
      exact (inv_smul_eq_iff.2 hbv.symm).trans (inv_smul_eq_iff.2 hav.symm).symm
    refine ⟨a⁻¹ * g₁, ⟨P₁.mul_mem (P₁.inv_mem ha) hg₁, hab ▸ P₂.mul_mem (P₂.inv_mem hb) hg₂⟩,
      ⟨⟨_, hne⟩, ⟨hv₁, hv₂⟩, ?_⟩⟩
    rw [mul_smul]
    exact (inv_smul_eq_iff.2 hav.symm).symm

end CubeComplex.HalfspaceSystem

namespace CubeComplex.Filling.Setting

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι}

/-- A subgroup and a convex set that it preserves and on which it has finitely many orbits. -/
structure IsPiece (S : Setting V P ι) (H : Subgroup G) (Z : Set V) : Prop where
  /-- The set is convex. -/
  convex : S.X.IsConvex Z
  /-- The set is not empty. -/
  nonempty : Z.Nonempty
  /-- The subgroup preserves the set. -/
  smul_mem : ∀ h ∈ H, ∀ v ∈ Z, h • v ∈ Z
  /-- The subgroup has finitely many orbits on the set. -/
  cofinite : ∃ F : Set V, F.Finite ∧ ∀ v ∈ Z, ∃ h ∈ H, h • v ∈ F

variable {H : Subgroup G} {Z : Set V} {δ B R : ℕ} (hS : S.IsPrepared G δ B R)
  (hZ : S.IsPiece H Z)

/-- The vertices of a piece. -/
def IsPiece.vertices : SubMulAction H V where
  carrier := Z
  smul_mem' h _ hv := hZ.smul_mem h h.2 _ hv

/-- The hyperplanes cutting a piece. -/
def IsPiece.walls : SubMulAction H P where
  carrier := {p | ∃ v ∈ Z, ∃ w ∈ Z, S.X.side p v ≠ S.X.side p w}
  smul_mem' h p := fun ⟨v, hv, w, hw, hp⟩ =>
    ⟨_, hZ.smul_mem h h.2 v hv, _, hZ.smul_mem h h.2 w hw,
      (HalfspaceSystem.side_smul_ne_iff hS.smul_step (h : G) p v w).2 hp⟩

/-- The cores meeting a piece. -/
def IsPiece.cores : SubMulAction H ι where
  carrier := {i | (S.core i ∩ Z).Nonempty}
  smul_mem' h i := fun ⟨v, hv, hv'⟩ =>
    ⟨(h : G) • v, hS.smul_mem_core h i v hv, hZ.smul_mem h h.2 v hv'⟩

/-- A hyperplane separating two vertices of a piece cuts it. -/
theorem IsPiece.mem_walls (p : P) (v : V) (hv : v ∈ Z) (w : V) (hw : w ∈ Z)
    (hp : S.X.side p v ≠ S.X.side p w) : p ∈ (IsPiece.walls hS hZ : Set P) :=
  ⟨v, hv, w, hw, hp⟩

/-- The setting of a piece. -/
def IsPiece.restrict : Setting (hZ.vertices) (IsPiece.walls hS hZ) (IsPiece.cores hS hZ) where
  X := S.X.restrict hZ.convex (IsPiece.mem_walls hS hZ)
  core i := Subtype.val ⁻¹' S.core i.1
  cls p := S.cls p.1

/-- Distances in a piece are those of the system. -/
theorem IsPiece.dist_eq (v w : hZ.vertices) :
    (IsPiece.restrict hS hZ).X.graph.dist v w = S.X.graph.dist v.1 w.1 :=
  HalfspaceSystem.dist_restrict (hZ := hZ.convex) (hQ := IsPiece.mem_walls hS hZ) v w

/-- The steps of a piece are steps. -/
theorem IsPiece.step_iff {v w : hZ.vertices} {p : IsPiece.walls hS hZ} :
    (IsPiece.restrict hS hZ).X.Step v p w ↔ S.X.Step v.1 p.1 w.1 :=
  HalfspaceSystem.step_restrict_iff (hZ := hZ.convex) (hQ := IsPiece.mem_walls hS hZ)

/-- Gates onto the cores of a piece are gates. -/
theorem IsPiece.isGate {i : IsPiece.cores hS hZ} {v g : hZ.vertices}
    (h : (IsPiece.restrict hS hZ).X.IsGate ((IsPiece.restrict hS hZ).core i) v g) :
    S.X.IsGate (S.core i.1) v.1 g.1 :=
  HalfspaceSystem.isGate_of_restrict (hZ := hZ.convex) (hQ := IsPiece.mem_walls hS hZ)
    (hS.convex_core i.1) i.2 h

/-- The stabiliser of a core of a piece. -/
theorem IsPiece.mem_stabilizer_cores {h : H} {i : IsPiece.cores hS hZ} :
    h ∈ stabilizer H i ↔ (h : G) ∈ stabilizer G i.1 :=
  Subtype.ext_iff

/-- A hyperplane cuts the core in the piece when it cuts both. -/
theorem IsPiece.cutsCore_restrict {p : IsPiece.walls hS hZ} {i : IsPiece.cores hS hZ}
    (h : S.CutsCore p.1 i.1) : (IsPiece.restrict hS hZ).CutsCore p i := by
  have half : ∀ s, ∃ x ∈ S.core i.1 ∩ Z, S.X.side p.1 x = s := by
    intro s
    have meets : ∀ {A : Set V}, (∃ v ∈ A, ∃ w ∈ A, S.X.side p.1 v ≠ S.X.side p.1 w) →
        (A ∩ {v | S.X.side p.1 v = s}).Nonempty := by
      rintro A ⟨v, hv, w, hw, hne⟩
      by_cases e : S.X.side p.1 v = s
      · exact ⟨v, hv, e⟩
      · refine ⟨w, hw, ?_⟩
        revert hne e
        show _ → _ → S.X.side p.1 w = s
        cases S.X.side p.1 v <;> cases S.X.side p.1 w <;> cases s <;> simp
    obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := HalfspaceSystem.exists_mem_inter_three (hS.convex_core i.1)
      hZ.convex (HalfspaceSystem.isConvex_halfspace p.1 s) i.2 (meets p.2) (meets h)
    exact ⟨x, ⟨hx, hx'⟩, hx''⟩
  obtain ⟨x, hx, hxs⟩ := half true
  obtain ⟨y, hy, hys⟩ := half false
  exact ⟨⟨x, hx.2⟩, hx.1, ⟨y, hy.2⟩, hy.1,
    show S.X.side p.1 x ≠ S.X.side p.1 y by rw [hxs, hys]; simp⟩

include hS in
/-- The setting of a piece is prepared, with the same constants. -/
theorem IsPiece.isPrepared : (IsPiece.restrict hS hZ).IsPrepared H δ B R where
  smul_step h {v p w} hs := (IsPiece.step_iff hS hZ).2
    (hS.smul_step (h : G) ((IsPiece.step_iff hS hZ).1 hs))
  nonempty := ⟨⟨hZ.nonempty.some, hZ.nonempty.some_mem⟩⟩
  finite_orbits := by
    obtain ⟨F, hF, hcov⟩ := hZ.cofinite
    have : Finite {v : hZ.vertices // v.1 ∈ F} :=
      Set.finite_coe_iff.2 (hF.preimage Subtype.val_injective.injOn)
    refine Finite.of_surjective (fun v : {v : hZ.vertices // v.1 ∈ F} =>
      (Quotient.mk'' v.1 : orbitRel.Quotient H hZ.vertices)) fun q => ?_
    induction q using Quotient.inductionOn' with
    | _ v =>
      obtain ⟨h, hh, hv⟩ := hcov v.1 v.2
      exact ⟨⟨(⟨h, hh⟩ : H) • v, hv⟩, Quotient.sound (orbitRel_apply.2 ⟨⟨h, hh⟩, rfl⟩)⟩
  finite_next v := ((hS.finite_next v.1).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨w, hw⟩ => ⟨w.1, (IsPiece.step_iff hS hZ).1 hw⟩
  free h v hv := Subtype.ext (hS.free (h : G) v.1 (congrArg Subtype.val hv))
  fourPoint x y z w := by
    simp only [IsPiece.dist_eq]
    exact hS.fourPoint x.1 y.1 z.1 w.1
  finite_cores := by
    classical
    obtain ⟨F, hF, hcov⟩ := hZ.cofinite
    have : ∀ f : V, Finite {i : ι // f ∈ S.core i} := by
      intro f
      have := hS.finite_cores
      choose Fc hFc hcovc using fun o : orbitRel.Quotient G ι => hS.core_cofinite o.out
      have : ∀ o, Finite (Fc o) := fun o => Set.finite_coe_iff.2 (hFc o)
      let rel : {i : ι // f ∈ S.core i} → (Σ o, Fc o) → Prop := fun i x =>
        ∃ g : G, g • i.1 = x.1.out ∧ g • f = x.2.1
      have hrel : ∀ i, ∃ x, rel i x := by
        intro i
        obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact (Quotient.out_eq
          (Quotient.mk'' i.1 : orbitRel.Quotient G ι)))
        have hg1 : g • i.1 = (Quotient.mk'' i.1 : orbitRel.Quotient G ι).out := hg
        obtain ⟨g', hg', hg''⟩ := hcovc _ (g • f) (hg1 ▸ hS.smul_mem_core g i.1 f i.2)
        exact ⟨⟨_, ⟨_, hg''⟩⟩, g' * g, by
          rw [mul_smul, hg1]; exact hg', mul_smul g' g f⟩
      refine Finite.of_injective (fun i => (hrel i).choose) fun i j hij => Subtype.ext ?_
      obtain ⟨g, hg, hgf⟩ := (hrel i).choose_spec
      obtain ⟨g', hg', hgf'⟩ := (hrel j).choose_spec
      simp only at hij
      rw [← hij] at hg' hgf'
      have : g = g' := inv_mul_eq_one.1 (hS.free _ f (by
        rw [mul_smul, inv_smul_eq_iff, hgf', hgf])) |>.symm
      exact smul_left_cancel g (hg.trans (hg'.symm.trans (by rw [this])))
    have : Finite {i : IsPiece.cores hS hZ // ∃ f ∈ F, f ∈ S.core i.1} := by
      have : Finite F := Set.finite_coe_iff.2 hF
      let g : {i : IsPiece.cores hS hZ // ∃ f ∈ F, f ∈ S.core i.1} →
          Σ f : F, {i : ι // (f : V) ∈ S.core i} := fun i =>
        ⟨⟨i.2.choose, i.2.choose_spec.1⟩, ⟨i.1.1, i.2.choose_spec.2⟩⟩
      exact Finite.of_injective g fun i j hij => Subtype.ext (Subtype.ext
        (congrArg (fun x : Σ f : F, {i : ι // (f : V) ∈ S.core i} => x.2.1) hij))
    refine Finite.of_surjective
      (fun i : {i : IsPiece.cores hS hZ // ∃ f ∈ F, f ∈ S.core i.1} =>
        (Quotient.mk'' i.1 : orbitRel.Quotient H (IsPiece.cores hS hZ))) fun q => ?_
    induction q using Quotient.inductionOn' with
    | _ i =>
      obtain ⟨v, hv, hvZ⟩ := i.2
      obtain ⟨h, hh, hvF⟩ := hcov v hvZ
      exact ⟨⟨(⟨h, hh⟩ : H) • i, h • v, hvF, hS.smul_mem_core h i.1 v hv⟩,
        Quotient.sound (orbitRel_apply.2 ⟨⟨h, hh⟩, rfl⟩)⟩
  smul_mem_core h i v hv := hS.smul_mem_core (h : G) i.1 v.1 hv
  convex_core i v hv w hw u hu := hS.convex_core i.1 v.1 hv w.1 hw u.1 fun p hp =>
    (em (p ∈ IsPiece.walls hS hZ)).elim (fun h => hu ⟨p, h⟩ hp) fun h =>
      by_contra fun hne => h ⟨u.1, u.2, v.1, v.2, hne⟩
  core_nonempty i := let ⟨v, hv, hv'⟩ := i.2; ⟨⟨v, hv'⟩, hv⟩
  core_cofinite i := by
    obtain ⟨F, hF, -, hcov⟩ := HalfspaceSystem.exists_finite_inter hS.free
      (hS.core_cofinite i.1) hZ.cofinite
    refine ⟨Subtype.val ⁻¹' F, hF.preimage Subtype.val_injective.injOn, fun v hv => ?_⟩
    obtain ⟨g, hg, hgv⟩ := hcov v.1 ⟨hv, v.2⟩
    exact ⟨⟨g, hg.2⟩, (IsPiece.mem_stabilizer_cores hS hZ).2 hg.1, hgv⟩
  malnormal i j hij := ((hS.malnormal i.1 j.1 fun e => hij (Subtype.ext e)).preimage
    Subtype.val_injective.injOn).subset fun h hh =>
      ⟨(IsPiece.mem_stabilizer_cores hS hZ).1 hh.1, (IsPiece.mem_stabilizer_cores hS hZ).1 hh.2⟩
  thick p i hinf := IsPiece.cutsCore_restrict hS hZ <| hS.thick p.1 i.1 fun hfin => hinf <|
    (hfin.preimage Subtype.val_injective.injOn).subset fun h hh =>
      ⟨(Subtype.ext_iff.1 hh.1 :), (IsPiece.mem_stabilizer_cores hS hZ).1 hh.2⟩
  overlap_core i j hij v hv w hw g g' hg hg' := by
    rw [IsPiece.dist_eq]
    exact hS.overlap_core i.1 j.1 (fun e => hij (Subtype.ext e)) v.1 hv w.1 hw g.1 g'.1
      (IsPiece.isGate hS hZ hg)
      (IsPiece.isGate hS hZ hg')
  overlap_carrier i p hcut v v' w w' hv hw g g' hg hg' := by
    rw [IsPiece.dist_eq]
    exact hS.overlap_carrier i.1 p.1 (fun h => hcut (IsPiece.cutsCore_restrict hS hZ h)) v.1 v'.1
      w.1 w'.1 ((IsPiece.step_iff hS hZ).1 hv) ((IsPiece.step_iff hS hZ).1 hw)
      g.1 g'.1 (IsPiece.isGate hS hZ hg)
      (IsPiece.isGate hS hZ hg')
  cls_smul h p := hS.cls_smul (h : G) p.1
  far p q hpq hc v v' w w' hv hw := by
    rw [IsPiece.dist_eq]
    exact hS.far p.1 q.1 (fun e => hpq (Subtype.ext e)) hc v.1 v'.1 w.1 w'.1
      ((IsPiece.step_iff hS hZ).1 hv) ((IsPiece.step_iff hS hZ).1 hw)
  even h v n := by
    have e := hS.even (h : G) v.1 n
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    convert e using 3
    ext p
    exact ⟨fun ⟨q, hq, e'⟩ => e' ▸ hq, fun hp =>
      ⟨⟨p, v.1, v.2, _, hZ.smul_mem h h.2 _ v.2, hp.2⟩, hp, rfl⟩⟩

include hS in
/-- Deep families restrict to deep families. -/
theorem IsPiece.isDeep {N : ι → Subgroup G} {L : ℕ} (hN : S.IsDeep G N L) :
    (IsPiece.restrict hS hZ).IsDeep H (fun i => (N i.1).subgroupOf H) L where
  le_stabilizer i h hh := (IsPiece.mem_stabilizer_cores hS hZ).2 (hN.le_stabilizer i.1 hh)
  conj_mem g i h hh := hN.conj_mem (g : G) i.1 h hh
  relIndex_ne_zero i := by
    have e : stabilizer H i = (stabilizer G i.1).subgroupOf H :=
      Subgroup.ext fun _ => IsPiece.mem_stabilizer_cores hS hZ
    rw [e]; unfold Subgroup.subgroupOf; rw [Subgroup.relIndex_comap, ← Subgroup.subgroupOf, Subgroup.subgroupOf_map_subtype]
    exact fun h => hN.relIndex_ne_zero i.1 (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)
  le_dist i h hh h1 v hv := by
    rw [IsPiece.dist_eq]
    exact hN.le_dist i.1 h hh (fun e => h1 (Subtype.ext e)) v.1 hv

end CubeComplex.Filling.Setting
