import Canon.DerivedGeometry.DG.Module
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The complex of maps between two dg modules

For dg modules `M` and `N` over a dg algebra `A`, a map of degree `n` is an additive map that
raises degrees by `n` and is `A`-linear up to the Koszul sign; the differential of such a map is
its graded commutator with the differentials.  The homology of this complex in degree `n` is the
group of homotopy classes of maps of degree `n`.

## Main definitions

* `DerivedGeometry.DGModule.gradedHom M N n`: the maps of degree `n`;
* `DerivedGeometry.DGModule.homD M N n`: the differential;
* `DerivedGeometry.DGModule.homHomology M N n`: the homology in degree `n`;
* `DerivedGeometry.DGModule.homComp`: composition on homology;
* `DerivedGeometry.DGModule.homId`: the class of the identity.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M N P : DGModule A)

/-- A *map of degree `n`* of dg modules: an additive map that sends degree `m` to degree `m + n`
and satisfies `f (a x) = (-1)^(n e) a f x` for `a` of degree `e`.  It need not commute with the
differentials.

See more: loday-vallette-algebraic-operads p.37
Convention: modules over a dg algebra in place of vector spaces, so maps are linear up to the Koszul sign; degrees are homological. -/
def gradedHom (n : ℤ) : AddSubgroup (M.carrier →+ N.carrier) where
  carrier := {f | (∀ {m : ℤ} {x : M.carrier}, x ∈ M.deg m → f x ∈ N.deg (m + n)) ∧
    ∀ {e : ℤ} {a : A.carrier}, a ∈ A.deg e → ∀ x, f (a • x) = ((n * e).negOnePow : ℤ) • (a • f x)}
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => by simp⟩
  add_mem' {f g} hf hg := ⟨fun hx => add_mem (hf.1 hx) (hg.1 hx), fun ha x => by
    simp [hf.2 ha x, hg.2 ha x, smul_add]⟩
  neg_mem' {f} hf := ⟨fun hx => neg_mem (hf.1 hx), fun ha x => by simp [hf.2 ha x]⟩

/-- The differential on maps of degree `n`, `f ↦ d f - (-1)^n f d`, as an operator on additive
maps.

See more: loday-vallette-algebraic-operads p.37 -/
def homD (n : ℤ) : (M.carrier →+ N.carrier) →+ (M.carrier →+ N.carrier) :=
  AddMonoidHom.mk' (fun f => N.d.comp f - (n.negOnePow : ℤ) • f.comp M.d) fun f g => by
    ext x
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.add_apply, AddMonoidHom.smul_apply, map_add, smul_add]
    abel

@[simp]
lemma homD_apply (n : ℤ) (f : M.carrier →+ N.carrier) (x : M.carrier) :
    homD M N n f x = N.d (f x) - (n.negOnePow : ℤ) • f (M.d x) :=
  rfl

lemma homD_mem {n : ℤ} {f : M.carrier →+ N.carrier} (hf : f ∈ gradedHom M N n) :
    homD M N n f ∈ gradedHom M N (n - 1) := by
  refine ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩
  · rw [homD_apply, show m + (n - 1) = m + n - 1 by ring]
    refine sub_mem (N.d_mem (hf.1 hx)) (zsmul_mem ?_ _)
    rw [show m + n - 1 = m - 1 + n by ring]
    exact hf.1 (M.d_mem hx)
  · rw [homD_apply, homD_apply, hf.2 ha, map_zsmul, N.d_smul _ ha, M.d_smul _ ha, map_add,
      map_zsmul, hf.2 (A.d_mem ha), hf.2 ha]
    simp only [smul_add, smul_sub, smul_comm a, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [show (n + n * (e - 1)) = n * e by ring, show (n - 1) * e = n * e + e - 2 * e by ring,
      show n + (e + n * e) = n + n * e + e by ring]
    simp only [Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one, Int.negOnePow_add,
      Units.val_mul]
    simp only [mul_comm, mul_left_comm]
    abel

lemma homD_homD (n : ℤ) (f : M.carrier →+ N.carrier) :
    homD M N (n - 1) (homD M N n f) = 0 := by
  ext x
  simp [M.d_d, N.d_d, map_sub, map_zsmul, Int.negOnePow_sub]

/-- The cycles of degree `n` in the complex of maps: the maps of degree `n` that commute with the
differentials up to the sign `(-1)^n`.

See more: loday-vallette-algebraic-operads p.37 -/
def homCycles (n : ℤ) : AddSubgroup (M.carrier →+ N.carrier) :=
  gradedHom M N n ⊓ (homD M N n).ker

/-- The boundaries of degree `n`: the differentials of the maps of degree `n + 1`.

See more: loday-vallette-algebraic-operads p.37 -/
def homBoundaries (n : ℤ) : AddSubgroup (M.carrier →+ N.carrier) :=
  (gradedHom M N (n + 1)).map (homD M N (n + 1))

/-- The homology in degree `n` of the complex of maps from `M` to `N`: cycles of degree `n`
modulo boundaries.

See more: loday-vallette-algebraic-operads p.37
Convention: homological degree n is the cohomological degree -n. -/
abbrev homHomology (n : ℤ) : Type u :=
  homCycles M N n ⧸ (homBoundaries M N n).addSubgroupOf (homCycles M N n)

variable {M N P}

/-- The class of a cycle in the homology of the complex of maps.

See more: loday-vallette-algebraic-operads p.37 -/
abbrev homClass {n : ℤ} (f : homCycles M N n) : homHomology M N n :=
  QuotientAddGroup.mk f

lemma homClass_eq_zero_iff {n : ℤ} (f : homCycles M N n) :
    homClass f = 0 ↔ ∃ g ∈ gradedHom M N (n + 1), homD M N (n + 1) g = f :=
  (QuotientAddGroup.eq_zero_iff f).trans AddSubgroup.mem_map

/-- A boundary is a cycle. -/
lemma homBoundaries_le_homCycles (n : ℤ) : homBoundaries M N n ≤ homCycles M N n := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨by simpa using homD_mem M N hg, by
    simpa using homD_homD M N (n + 1) g⟩

lemma comp_mem_gradedHom {m n : ℤ} {g : N.carrier →+ P.carrier} {f : M.carrier →+ N.carrier}
    (hg : g ∈ gradedHom N P m) (hf : f ∈ gradedHom M N n) :
    g.comp f ∈ gradedHom M P (n + m) := by
  refine ⟨fun {l x} hx => ?_, fun {e a} ha x => ?_⟩
  · rw [← add_assoc]
    exact hg.1 (hf.1 hx)
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hf.2 ha, map_zsmul, hg.2 ha, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 3
    ring

lemma homD_comp (m n : ℤ) (g : N.carrier →+ P.carrier) (f : M.carrier →+ N.carrier) :
    homD M P (n + m) (g.comp f) =
      (homD N P m g).comp f + (m.negOnePow : ℤ) • g.comp (homD M N n f) := by
  ext x
  simp only [homD_apply, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.smul_apply, map_sub, map_zsmul, Int.negOnePow_add, Units.val_mul]
  module

lemma comp_mem_homCycles {m n l : ℤ} (h : n + m = l) {g : N.carrier →+ P.carrier}
    {f : M.carrier →+ N.carrier} (hg : g ∈ homCycles N P m) (hf : f ∈ homCycles M N n) :
    g.comp f ∈ homCycles M P l := by
  subst h
  refine ⟨comp_mem_gradedHom hg.1 hf.1, ?_⟩
  have hg' : homD N P m g = 0 := hg.2
  have hf' : homD M N n f = 0 := hf.2
  change homD M P (n + m) (g.comp f) = 0
  simp [homD_comp, hg', hf']

/-- A cycle followed by a boundary is a boundary. -/
lemma comp_boundary_left {m n l : ℤ} (h : n + m = l) {g : N.carrier →+ P.carrier}
    {f : M.carrier →+ N.carrier} (hg : g ∈ homBoundaries N P m) (hf : f ∈ homCycles M N n) :
    g.comp f ∈ homBoundaries M P l := by
  subst h
  obtain ⟨g, hg, rfl⟩ := hg
  have hf' : homD M N n f = 0 := hf.2
  refine ⟨g.comp f, (show n + (m + 1) = n + m + 1 by ring) ▸ comp_mem_gradedHom hg hf.1, ?_⟩
  rw [show n + m + 1 = n + (m + 1) by ring, homD_comp, hf']
  simp

/-- A boundary followed by a cycle is a boundary. -/
lemma comp_boundary_right {m n l : ℤ} (h : n + m = l) {g : N.carrier →+ P.carrier}
    {f : M.carrier →+ N.carrier} (hg : g ∈ homCycles N P m) (hf : f ∈ homBoundaries M N n) :
    g.comp f ∈ homBoundaries M P l := by
  subst h
  obtain ⟨f, hf, rfl⟩ := hf
  have hg' : homD N P m g = 0 := hg.2
  refine ⟨(m.negOnePow : ℤ) • g.comp f, zsmul_mem
    ((show n + 1 + m = n + m + 1 by ring) ▸ comp_mem_gradedHom hg.1 hf) _, ?_⟩
  rw [map_zsmul, show n + m + 1 = n + 1 + m by ring, homD_comp, hg']
  ext x
  simp [smul_smul, ← Units.val_mul, Int.units_mul_self]

/-- Composition on homology: a class of degree `m` after a class of degree `n` has degree
`n + m`, the class of the composite of cycles.

See more: loday-vallette-algebraic-operads p.37
Convention: no sign enters; the Koszul sign is carried by the linearity rule of the maps. -/
def homComp {m n l : ℤ} (h : n + m = l) :
    homHomology N P m →+ homHomology M N n →+ homHomology M P l :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun g => QuotientAddGroup.lift _
      (AddMonoidHom.mk' (fun f => homClass ⟨g.1.comp f.1, comp_mem_homCycles h g.2 f.2⟩)
        fun f f' => congrArg homClass (Subtype.ext (AddMonoidHom.comp_add g.1 f.1 f'.1)))
      fun _ hf => (QuotientAddGroup.eq_zero_iff _).2 (comp_boundary_right h g.2 hf))
      fun g g' => QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun f =>
        congrArg homClass (Subtype.ext (AddMonoidHom.add_comp g.1 g'.1 f.1))))
    fun _ hg => QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun f =>
      (QuotientAddGroup.eq_zero_iff _).2 (comp_boundary_left h hg f.2))

@[simp]
lemma homComp_homClass {m n l : ℤ} (h : n + m = l) (g : homCycles N P m) (f : homCycles M N n) :
    homComp h (homClass g) (homClass f) =
      homClass ⟨g.1.comp f.1, comp_mem_homCycles h g.2 f.2⟩ :=
  rfl

variable (M)

/-- The class of the identity, in degree zero. -/
def homId : homHomology M M 0 :=
  homClass ⟨AddMonoidHom.id M.carrier, ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩, by
    change homD M M 0 (AddMonoidHom.id M.carrier) = 0
    ext x
    simp⟩

end DerivedGeometry.DGModule
