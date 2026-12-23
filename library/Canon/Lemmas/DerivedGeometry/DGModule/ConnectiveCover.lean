import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution

/-!
# Truncation of dg modules from below

Over an algebra without elements of negative degree a dg module `M` has, for each `n`, a submodule
consisting of the elements of degree above `n` and the cycles of degree `n`.  Its homology is that
of `M` from degree `n` on and zero below, and it is coherent when `M` is.  It has a semifree model.

## Main definitions and results

* `DerivedGeometry.DGModule.connectiveCover M hA n`, with its inclusion `connectiveCoverι`;
* `DerivedGeometry.DGModule.exists_semifree_connectiveCover`.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A)

/-- The elements of degree `m` in the truncation below degree `n`. -/
def coverPiece (n m : ℤ) : AddSubgroup M.carrier :=
  if n < m then M.deg m else if m = n then M.cycles n else ⊥

variable {M} {n m : ℤ}

theorem coverPiece_le : M.coverPiece n m ≤ M.deg m := by
  unfold coverPiece
  split_ifs with h₁ h₂
  · exact le_rfl
  · subst h₂; exact inf_le_left
  · exact bot_le

theorem coverPiece_of_lt (h : n < m) : M.coverPiece n m = M.deg m :=
  if_pos h

theorem coverPiece_self : M.coverPiece n n = M.cycles n := by
  rw [coverPiece, if_neg (lt_irrefl n), if_pos rfl]

theorem coverPiece_of_gt (h : m < n) : M.coverPiece n m = ⊥ := by
  rw [coverPiece, if_neg (not_lt.2 h.le), if_neg h.ne]

theorem d_mem_coverPiece {x : M.carrier} (hx : x ∈ M.coverPiece n m) :
    M.d x ∈ M.coverPiece n (m - 1) := by
  rcases lt_trichotomy m n with h | rfl | h
  · rw [coverPiece_of_gt h, AddSubgroup.mem_bot] at hx
    subst hx
    rw [map_zero]
    exact zero_mem _
  · rw [coverPiece_self] at hx
    rw [show M.d x = 0 from hx.2]
    exact zero_mem _
  · rw [coverPiece_of_lt h] at hx
    rcases (show n ≤ m - 1 by omega).lt_or_eq with h' | h'
    · rw [coverPiece_of_lt h']
      exact M.d_mem hx
    · rw [← h', coverPiece_self]
      exact ⟨h' ▸ M.d_mem hx, M.d_d x⟩

theorem smul_mem_coverPiece (hA : ∀ e < 0, A.deg e = ⊥) {e : ℤ} {a : A.carrier}
    (ha : a ∈ A.deg e) {x : M.carrier} (hx : x ∈ M.coverPiece n m) :
    a • x ∈ M.coverPiece n (e + m) := by
  rcases lt_trichotomy e 0 with he | rfl | he
  · rw [hA e he, Submodule.mem_bot] at ha
    subst ha
    rw [zero_smul]
    exact zero_mem _
  · rcases lt_trichotomy m n with h | rfl | h
    · rw [coverPiece_of_gt h, AddSubgroup.mem_bot] at hx
      subst hx
      rw [smul_zero]
      exact zero_mem _
    · rw [coverPiece_self] at hx
      rw [zero_add, coverPiece_self]
      refine ⟨by simpa using M.smul_mem ha hx.1, ?_⟩
      have hda : A.d a = 0 := by
        have h' := A.d_mem ha
        rwa [hA (0 - 1) (by omega), Submodule.mem_bot] at h'
      show M.d (a • x) = 0
      rw [M.d_smul _ ha, hda, zero_smul, show M.d x = 0 from hx.2, smul_zero, smul_zero,
        add_zero]
    · rw [zero_add, coverPiece_of_lt h] at *
      simpa using M.smul_mem ha hx
  · by_cases h : m < n
    · rw [coverPiece_of_gt h, AddSubgroup.mem_bot] at hx
      subst hx
      rw [smul_zero]
      exact zero_mem _
    · rw [coverPiece_of_lt (show n < e + m by omega)]
      exact M.smul_mem ha (coverPiece_le hx)

variable (M) (hA : ∀ e < 0, A.deg e = ⊥) (n)

/-- The underlying submodule of the truncation below degree `n`. -/
def coverSubmodule : Submodule A.carrier M.carrier where
  toAddSubmonoid := (⨆ m, M.coverPiece n m).toAddSubmonoid
  smul_mem' a x hx := by
    show a • x ∈ ⨆ m, M.coverPiece n m
    refine AddSubgroup.iSup_induction (M.coverPiece n)
      (C := fun x => a • x ∈ ⨆ m, M.coverPiece n m) hx (fun m y hy => ?_) ?_ fun y z hy hz => ?_
    · induction a using DirectSum.Decomposition.inductionOn A.deg with
      | zero => rw [zero_smul]; exact zero_mem _
      | homogeneous a => exact AddSubgroup.mem_iSup_of_mem _ (smul_mem_coverPiece hA a.2 hy)
      | add a b ha hb => rw [add_smul]; exact add_mem ha hb
    · rw [smul_zero]; exact zero_mem _
    · rw [smul_add]; exact add_mem hy hz

variable {M n}

theorem component_mem_coverPiece {x : M.carrier} (hx : x ∈ M.coverSubmodule n hA) (m : ℤ) :
    M.component m x ∈ M.coverPiece n m := by
  change x ∈ ⨆ m, M.coverPiece n m at hx
  refine AddSubgroup.iSup_induction (M.coverPiece n)
    (C := fun y => M.component m y ∈ M.coverPiece n m) hx (fun p y hy => ?_) ?_ fun y z hy hz => ?_
  · rcases eq_or_ne p m with rfl | h
    · rwa [component_of_mem (coverPiece_le hy)]
    · rw [component_of_mem_ne (coverPiece_le hy) h]
      exact zero_mem _
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hy hz

theorem mem_coverPiece_of_mem {x : M.carrier} (hx : x ∈ M.coverSubmodule n hA)
    (hm : x ∈ M.deg m) : x ∈ M.coverPiece n m :=
  component_of_mem hm ▸ component_mem_coverPiece hA hx m

theorem coverPiece_mem {x : M.carrier} (hx : x ∈ M.coverPiece n m) :
    x ∈ M.coverSubmodule n hA :=
  AddSubgroup.mem_iSup_of_mem m hx

variable (M n)

/-- The truncation below degree `n`: everything above `n` and the cycles in degree `n`. -/
noncomputable def connectiveCover : DGModule A where
  carrier := M.coverSubmodule n hA
  deg m := (M.deg m).comap (M.coverSubmodule n hA).subtype.toAddMonoidHom
  isInternal := by
    classical
    let _ := M.isInternal.chooseDecomposition
    let ι : ∀ m, ((M.deg m).comap (M.coverSubmodule n hA).subtype.toAddMonoidHom) →+ M.deg m :=
      fun m => AddMonoidHom.mk' (fun x => ⟨x.1.1, x.2⟩) fun _ _ => rfl
    refine ⟨fun z w hzw => ?_, fun x => ?_⟩
    · have key : ∀ z, DirectSum.coeAddMonoidHom M.deg (DirectSum.map ι z) =
          (DirectSum.coeAddMonoidHom _ z : M.coverSubmodule n hA).1 := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of m x =>
          rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          rfl
        | add z w hz hw => simp only [map_add, hz, hw]; rfl
      refine (DirectSum.map_injective ι).2 (fun m x y h => ?_)
        (M.isInternal.injective ((key z).trans ((congrArg Subtype.val hzw).trans (key w).symm)))
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · obtain ⟨x, hx⟩ := x
      refine ⟨∑ m ∈ (decompose M.deg x).support, DirectSum.of _ m
        ⟨⟨M.component m x, coverPiece_mem hA (component_mem_coverPiece hA hx m)⟩,
          M.component_mem m x⟩, Subtype.ext ?_⟩
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      simp only [DirectSum.coeAddMonoidHom_of]
      exact DirectSum.sum_support_decompose M.deg x
  smul_mem ha hx := M.smul_mem ha hx
  d := AddMonoidHom.mk' (fun x => ⟨M.d x.1, by
      obtain ⟨x, hx⟩ := x
      change x ∈ ⨆ m, M.coverPiece n m at hx
      show M.d x ∈ ⨆ m, M.coverPiece n m
      refine AddSubgroup.iSup_induction (M.coverPiece n)
        (C := fun y => M.d y ∈ ⨆ m, M.coverPiece n m) hx
        (fun p y hy => AddSubgroup.mem_iSup_of_mem _ (d_mem_coverPiece hy)) ?_ fun y z hy hz => ?_
      · rw [map_zero]; exact zero_mem _
      · rw [map_add]; exact add_mem hy hz⟩)
    fun x y => Subtype.ext (map_add M.d x.1 y.1)
  d_mem hx := M.d_mem hx
  d_d x := Subtype.ext (M.d_d x.1)
  d_smul x ha := Subtype.ext (M.d_smul x.1 ha)

/-- The inclusion of the truncation. -/
noncomputable def connectiveCoverι : M.connectiveCover n hA ⟶ M where
  toLinearMap := (M.coverSubmodule n hA).subtype
  map_mem hx := hx
  map_d _ := rfl

variable {M n}

/-- The truncation has no homology below degree `n`. -/
theorem homologyVanishes_connectiveCover {i : ℤ} (hi : i < n) :
    (M.connectiveCover n hA).HomologyVanishes i := fun x hx => by
  have h := mem_coverPiece_of_mem hA x.2 hx.1
  rw [coverPiece_of_gt hi, AddSubgroup.mem_bot] at h
  rw [show x = 0 from Subtype.ext h]
  exact zero_mem _

/-- From degree `n` on every class of `M` comes from the truncation. -/
theorem connectiveCoverι_surjOn {i : ℤ} (hi : n ≤ i) {y : M.carrier} (hy : y ∈ M.cycles i) :
    ∃ x ∈ (M.connectiveCover n hA).cycles i,
      (M.connectiveCoverι n hA).toLinearMap x - y ∈ M.boundaries i := by
  have hy' : y ∈ M.coverPiece n i := by
    rcases hi.lt_or_eq with h | rfl
    · rw [coverPiece_of_lt h]; exact hy.1
    · rwa [coverPiece_self]
  refine ⟨⟨y, coverPiece_mem hA hy'⟩, ⟨hy.1, Subtype.ext hy.2⟩, ?_⟩
  rw [show (M.connectiveCoverι n hA).toLinearMap ⟨y, _⟩ - y = y - y from rfl, sub_self]
  exact zero_mem _

/-- From degree `n` on the truncation is injective on homology. -/
theorem connectiveCoverι_injOn {i : ℤ} (hi : n ≤ i) {x : (M.connectiveCover n hA).carrier}
    (hxb : (M.connectiveCoverι n hA).toLinearMap x ∈ M.boundaries i) :
    x ∈ (M.connectiveCover n hA).boundaries i := by
  obtain ⟨w, hw, hwx⟩ := hxb
  have hwn : w ∈ M.coverPiece n (i + 1) := by
    rw [coverPiece_of_lt (by omega)]
    exact hw
  exact ⟨⟨w, coverPiece_mem hA hwn⟩, hw, Subtype.ext hwx⟩

/-- Where the module has no homology the truncation has none. -/
theorem HomologyVanishes.connectiveCover {i : ℤ} (h : M.HomologyVanishes i) :
    (M.connectiveCover n hA).HomologyVanishes i := by
  rcases lt_or_ge i n with hi | hi
  · exact homologyVanishes_connectiveCover hA hi
  · exact h.of_injOn _ fun _ _ hb => connectiveCoverι_injOn hA hi hb

/-- The truncation of a coherent module is coherent. -/
theorem IsCoherent.connectiveCover (h : M.IsCoherent) :
    (M.connectiveCover n hA).IsCoherent := by
  refine ⟨h.1.imp fun _ hb => hb.imp fun _ hab i hi => (hab i hi).connectiveCover hA, fun i => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact ⟨∅, by simp, (homologyVanishes_connectiveCover hA hi).trans le_sup_right⟩
  · exact (h.2 i).of_bijOn _ (fun _ hy => connectiveCoverι_surjOn hA hi hy)
      fun _ _ hb => connectiveCoverι_injOn hA hi hb

variable (M n)

include hA in
/-- A semifree module mapping to `M`, bijectively on homology from degree `n` on, without
homology below, coherent with `M`. -/
theorem exists_semifree_connectiveCover :
    ∃ (P : SemifreeModule A) (f : P.toDGModule ⟶ M),
      (∀ i < n, P.toDGModule.HomologyVanishes i) ∧
      (∀ i, n ≤ i → (∀ y ∈ M.cycles i, ∃ x ∈ P.toDGModule.cycles i,
          f.toLinearMap x - y ∈ M.boundaries i) ∧
        ∀ x ∈ P.toDGModule.cycles i, f.toLinearMap x ∈ M.boundaries i →
          x ∈ P.toDGModule.boundaries i) ∧
      (∀ i, M.HomologyVanishes i → P.toDGModule.HomologyVanishes i) ∧
      (M.IsCoherent → P.toDGModule.IsCoherent) := by
  obtain ⟨P, g, hg⟩ := exists_semifree_resolution (M.connectiveCover n hA)
  have hq := hg.quasiIsomorphisms
  refine ⟨P, g ≫ M.connectiveCoverι n hA,
    fun i hi => (homologyVanishes_connectiveCover hA hi).of_injOn g (hq i).2,
    fun i hi => ⟨fun y hy => ?_, fun x hx hb => (hq i).2 x hx
      (connectiveCoverι_injOn hA hi hb)⟩,
    fun i hi => (hi.connectiveCover hA).of_injOn g (hq i).2,
    fun hM => (hM.connectiveCover hA).of_quasiIso g hq⟩
  obtain ⟨c, hc, hcy⟩ := connectiveCoverι_surjOn hA hi hy
  obtain ⟨x, hx, hxc⟩ := (hq i).1 c hc
  refine ⟨x, hx, ?_⟩
  have h := add_mem (map_mem_boundaries (M.connectiveCoverι n hA) hxc) hcy
  rwa [map_sub, sub_add_sub_cancel] at h

end DerivedGeometry.DGModule
