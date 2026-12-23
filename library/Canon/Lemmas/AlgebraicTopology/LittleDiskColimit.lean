/-
Continuity of the operations on configurations of little disks, and their colimit topology.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Composition
import Canon.Topology.SequentialColimit.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The spaces of configurations of little disks

Let `E` be a real normed space.  The little disks in `E` are topologised by their radius and
their centre, and the configurations of `j` little disks as a subspace of the `j`-fold product.
This file proves that the image under a linear isometry, the reordering of the entries and the
operadic composition are continuous for these topologies, that the spaces of configurations in a
finite-dimensional space are locally compact, and that the spaces of configurations in the
terms of an exhausting sequence of subspaces of `E` present the configurations in `E`, with the
colimit topology of the stages, as a sequential colimit.  It also proves the laws of an operad
for the reordering and the composition of configurations.
-/

noncomputable section

namespace Operad

universe u

open Function Topology

namespace LittleDisk

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The parameters `(a, b)` depend continuously on the little disk. -/
theorem continuous_params : Continuous fun d : LittleDisk E ↦ (d.radius, d.centre) :=
  continuous_induced_dom

/-- The radius depends continuously on the little disk. -/
theorem continuous_radius : Continuous (radius : LittleDisk E → ℝ) :=
  continuous_fst.comp continuous_params

/-- The centre depends continuously on the little disk. -/
theorem continuous_centre : Continuous (centre : LittleDisk E → E) :=
  continuous_snd.comp continuous_params

/-- The topology of the little disks is induced by their parameters, the radius and the centre. -/
theorem isInducing_params : IsInducing fun d : LittleDisk E ↦ (d.radius, d.centre) :=
  ⟨rfl⟩

/-- A map into the little disks is continuous when its radius and its centre are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → LittleDisk E} :
    Continuous f ↔ Continuous (fun x ↦ (f x).radius) ∧ Continuous fun x ↦ (f x).centre :=
  isInducing_params.continuous_iff.trans
    ⟨fun h ↦ ⟨continuous_fst.comp h, continuous_snd.comp h⟩, fun h ↦ h.1.prodMk h.2⟩

/-- A little disk is determined by its radius and its centre. -/
theorem params_injective : Injective fun d : LittleDisk E ↦ (d.radius, d.centre) :=
  fun _ _ h ↦ LittleDisk.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The space of little disks is Hausdorff. -/
instance : T2Space (LittleDisk E) :=
  T2Space.of_injective_continuous params_injective continuous_params

/-- The parameters of the little disks form the set `0 < a`, `a + ‖b‖ ≤ 1`, with `a = 1` when the
space is zero. -/
theorem range_params : Set.range (fun d : LittleDisk E ↦ (d.radius, d.centre)) =
    {p : ℝ × E | 0 < p.1} ∩
      {p : ℝ × E | p.1 + ‖p.2‖ ≤ 1 ∧ (Subsingleton E → p.1 = 1)} :=
  Set.ext fun p ↦
    ⟨by rintro ⟨d, rfl⟩; exact ⟨d.radius_pos, d.radius_add_norm_le, d.radius_eq_one⟩,
    fun h ↦ ⟨⟨p.1, p.2, h.1, h.2.1, h.2.2⟩, rfl⟩⟩

/-- The little disks in a finite-dimensional space form a locally compact space. -/
theorem locallyCompactSpace [FiniteDimensional ℝ E] : LocallyCompactSpace (LittleDisk E) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine isInducing_params.locallyCompactSpace
    ⟨_, _, isOpen_lt continuous_const continuous_fst, ?_, range_params⟩
  exact (isClosed_le (continuous_fst.add continuous_snd.norm) continuous_const).inter
    (isClosed_imp isOpen_const (isClosed_eq continuous_fst continuous_const))

/-- The composite of two little disks depends continuously on them. -/
theorem continuous_comp : Continuous fun p : LittleDisk E × LittleDisk E ↦ p.1.comp p.2 :=
  continuous_iff.2
    ⟨(continuous_radius.comp continuous_fst).mul (continuous_radius.comp continuous_snd),
      ((continuous_radius.comp continuous_fst).smul (continuous_centre.comp continuous_snd)).add
        (continuous_centre.comp continuous_fst)⟩

end LittleDisk

namespace LittleDiskConfig

section Entries

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {j : ℕ}

/-- The `r`-th disk depends continuously on the configuration. -/
theorem continuous_apply (r : Fin j) : Continuous fun c : LittleDiskConfig E j ↦ c.1 r :=
  (_root_.continuous_apply r).comp continuous_subtype_val

/-- A map into the configurations is continuous when each of its entries is. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → LittleDiskConfig E j} :
    Continuous f ↔ ∀ r, Continuous fun x ↦ (f x).1 r :=
  ⟨fun h r ↦ (continuous_apply r).comp h, fun h ↦ (continuous_pi h).subtype_mk _⟩

/-- The space of configurations of `j` little disks is Hausdorff. -/
instance : T2Space (LittleDiskConfig E j) :=
  inferInstanceAs (T2Space {c : Fin j → LittleDisk E // Pairwise fun r s ↦ (c r).Apart (c s)})

/-- The tuples of pairwise nonoverlapping little disks form a closed set of tuples. -/
theorem isClosed_setOf_pairwise_apart :
    IsClosed {c : Fin j → LittleDisk E | Pairwise fun r s ↦ (c r).Apart (c s)} := by
  simp only [Pairwise, LittleDisk.apart_iff, Set.ofPred_forall]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ ?_
  · exact (LittleDisk.continuous_radius.comp (_root_.continuous_apply r)).add
      (LittleDisk.continuous_radius.comp (_root_.continuous_apply s))
  · exact ((LittleDisk.continuous_centre.comp (_root_.continuous_apply r)).sub
      (LittleDisk.continuous_centre.comp (_root_.continuous_apply s))).norm

/-- The reordering of the entries of a configuration is continuous. -/
theorem continuous_relabel {m n : ℕ} (e : Fin m ≃ Fin n) :
    Continuous fun c : LittleDiskConfig E m ↦
      (⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩ : LittleDiskConfig E n) :=
  continuous_iff.2 fun r ↦ continuous_apply (e.symm r)

end Entries

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Type u}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {j : ℕ}

/-- The image of a configuration under a linear isometry depends continuously on it. -/
theorem continuous_map (f : E →ₗᵢ[ℝ] F) : Continuous (map f (j := j)) :=
  continuous_iff.2 fun r ↦ LittleDisk.continuous_iff.2
    ⟨show Continuous fun c : LittleDiskConfig E j ↦ (c.1 r).radius from
        LittleDisk.continuous_radius.comp (continuous_apply r),
      show Continuous fun c : LittleDiskConfig E j ↦ f (c.1 r).centre from
        f.continuous.comp (LittleDisk.continuous_centre.comp (continuous_apply r))⟩

/-- A configuration is determined by its image under a linear isometry. -/
theorem map_injective (f : E →ₗᵢ[ℝ] F) : Injective (map f (j := j)) := fun c c' h ↦
  Subtype.ext (funext fun r ↦
    have h' : (map f c).1 r = (map f c').1 r := congrFun (congrArg Subtype.val h) r
    LittleDisk.ext (congrArg LittleDisk.radius h' :)
      (f.injective (congrArg LittleDisk.centre h' :)))

/-- The image under a linear isometry that fixes every vector is the configuration itself. -/
theorem map_eq_self (f : E →ₗᵢ[ℝ] E) (hf : ∀ x, f x = x) (c : LittleDiskConfig E j) :
    map f c = c :=
  Subtype.ext (funext fun _ ↦ LittleDisk.ext rfl (hf _))

/-- The image under a composite of linear isometries is the image of the image. -/
theorem map_eq_map_map {F' : Type u} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (f : E →ₗᵢ[ℝ] F') (g : F →ₗᵢ[ℝ] F') (h : E →ₗᵢ[ℝ] F) (hf : ∀ x, f x = g (h x))
    (c : LittleDiskConfig E j) : map f c = map g (map h c) :=
  Subtype.ext (funext fun _ ↦ LittleDisk.ext rfl (hf _))

/-- A configuration whose centres lie in a subspace `V`, and whose radii are `1` if `V` is zero,
comes from a configuration in `V`. -/
theorem exists_map_subtypeₗᵢ_eq (V : Submodule ℝ E)
    (c : LittleDiskConfig E j) (h : ∀ r, (c.1 r).centre ∈ V)
    (hV : ∀ r, Subsingleton V → (c.1 r).radius = 1) :
    ∃ c' : LittleDiskConfig V j, map V.subtypeₗᵢ c' = c :=
  ⟨⟨fun r ↦ ⟨(c.1 r).radius, ⟨(c.1 r).centre, h r⟩, (c.1 r).radius_pos,
    (c.1 r).radius_add_norm_le, hV r⟩, fun r s hrs ↦ (LittleDisk.apart_iff _ _).2 (by
      have := (LittleDisk.apart_iff _ _).1 (c.2 hrs)
      exact this)⟩, rfl⟩

/-- The composition of configurations is continuous. -/
theorem continuous_comp {k : ℕ} (js : Fin k → ℕ) :
    Continuous fun p : LittleDiskConfig E k × (∀ i, LittleDiskConfig E (js i)) ↦
      comp js p.1 p.2 := by
  refine continuous_iff.2 fun m ↦ ?_
  have h1 : Continuous fun p : LittleDiskConfig E k × (∀ i, LittleDiskConfig E (js i)) ↦
      p.1.1 (finSigmaFinEquiv.symm m).1 := (continuous_apply _).comp continuous_fst
  have h2 : Continuous fun p : LittleDiskConfig E k × (∀ i, LittleDiskConfig E (js i)) ↦
      (p.2 (finSigmaFinEquiv.symm m).1).1 (finSigmaFinEquiv.symm m).2 :=
    (continuous_apply _).comp ((_root_.continuous_apply (finSigmaFinEquiv.symm m).1).comp
      continuous_snd)
  exact LittleDisk.continuous_comp.comp (h1.prodMk h2)

/-- Composition commutes with the image under a linear isometry. -/
theorem map_comp (f : E →ₗᵢ[ℝ] F) {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig E k)
    (d : ∀ i, LittleDiskConfig E (js i)) :
    map f (comp js c d) = comp js (map f c) fun i ↦ map f (d i) :=
  Subtype.ext (funext fun m ↦ LittleDisk.ext rfl (by
    change f (((c.1 (finSigmaFinEquiv.symm m).1).comp
      ((d (finSigmaFinEquiv.symm m).1).1 (finSigmaFinEquiv.symm m).2)).centre) = _
    simp only [LittleDisk.comp, map_add, map_smul]
    rfl))

/-- The configurations of little disks in a finite-dimensional space form a locally compact
space. -/
theorem locallyCompactSpace [FiniteDimensional ℝ E] :
    LocallyCompactSpace (LittleDiskConfig E j) := by
  have := LittleDisk.locallyCompactSpace (E := E)
  exact (isClosed_setOf_pairwise_apart (E := E) (j := j)).locallyCompactSpace

/-- Let `V i` be subspaces of `E` and let `V (A 0) ≤ V (A 1) ≤ …` be a sequence of them that
exhausts `E` and into whose terms every `V i` falls.  Then the configurations of little disks
in `E`, with the colimit topology of the spaces of configurations in the `V i`, are the colimit
of the sequence of the spaces of configurations in the `V (A n)`. -/
theorem isSeqColimit_iSup_coinduced {ι : Sort*} (V : ι → Submodule ℝ E) (A : ℕ → ι)
    (hmono : Monotone fun n ↦ V (A n)) (hcof : ∀ i, ∃ n, V i ≤ V (A n))
    (hex : ∀ x : E, ∃ n, x ∈ V (A n)) (j : ℕ) :
    @IsSeqUnion (LittleDiskConfig E j)
      (⨆ i, TopologicalSpace.coinduced (map (V i).subtypeₗᵢ) inferInstance)
      (fun n ↦ LittleDiskConfig (V (A n)) j) _ fun n ↦ map (V (A n)).subtypeₗᵢ := by
  let incl : ∀ {W W' : Submodule ℝ E}, W ≤ W' → (W →ₗᵢ[ℝ] W') := fun h ↦
    { toLinearMap := Submodule.inclusion h, norm_map' := fun _ ↦ rfl }
  refine @IsSeqUnion.mk _ (_) _ _ _ (fun n ↦ map_injective _)
    (fun n ↦ ⟨map (incl (hmono n.le_succ)), continuous_map _, rfl⟩) (fun c ↦ ?_) (fun S ↦ ?_)
  · choose N hN using fun r ↦ hex (c.1 r).centre
    obtain ⟨x₀, hx₀⟩ : ∃ x : E, x = 0 → Subsingleton E := by
      rcases subsingleton_or_nontrivial E with hE | hE
      · exact ⟨0, fun _ ↦ hE⟩
      · obtain ⟨x, hx⟩ := exists_ne (0 : E)
        exact ⟨x, fun h ↦ absurd h hx⟩
    obtain ⟨n₀, hn₀⟩ := hex x₀
    obtain ⟨c', hc'⟩ := exists_map_subtypeₗᵢ_eq (V (A (max n₀ (Finset.univ.sup N))))
      c (fun r ↦ hmono ((Finset.le_sup (Finset.mem_univ r)).trans (le_max_right _ _)) (hN r))
      fun r hs ↦ (c.1 r).radius_eq_one (hx₀ (congrArg Subtype.val
        (Subsingleton.elim (⟨x₀, hmono (le_max_left _ _) hn₀⟩ :
          V (A (max n₀ (Finset.univ.sup N)))) 0)))
    exact ⟨_, c', hc'⟩
  · refine isOpen_iSup_iff.trans ⟨fun h n ↦ isOpen_coinduced.1 (h (A n)), fun h i ↦
      isOpen_coinduced.2 ?_⟩
    obtain ⟨n, hn⟩ := hcof i
    exact (h n).preimage (continuous_map (incl hn))

section Laws

/-- The unit law on the left: composing the identity disk with a configuration reorders it
along the canonical bijection. -/
theorem one_comp (one : LittleDiskConfig E 1) (h : (one.1 0).radius = 1)
    (h' : (one.1 0).centre = 0) (c : LittleDiskConfig E j) :
    (comp (fun _ : Fin 1 ↦ j) one fun _ ↦ c).1 =
      c.1 ∘ ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin j).symm.trans finSigmaFinEquiv).symm := by
  dsimp only [comp]
  rw [Equiv.eq_comp_symm]
  funext l
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
    Equiv.symm_apply_apply]
  ext <;> simp only [LittleDisk.comp, Fin.default_eq_zero, h, h', one_mul, one_smul, add_zero]

/-- The unit law on the right: composing a configuration with identity disks reorders it
along the canonical bijection. -/
theorem comp_one (one : LittleDiskConfig E 1) (h : (one.1 0).radius = 1)
    (h' : (one.1 0).centre = 0) {k : ℕ} (c : LittleDiskConfig E k) :
    (comp (fun _ : Fin k ↦ 1) c fun _ ↦ one).1 =
      c.1 ∘ ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv).symm := by
  dsimp only [comp]
  rw [Equiv.eq_comp_symm]
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
    Equiv.symm_apply_apply]
  ext <;> simp only [LittleDisk.comp, Fin.default_eq_zero, h, h', mul_one, smul_zero, zero_add]

/-- The associativity law of the composition of configurations. -/
theorem comp_assoc {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ)
    (c : LittleDiskConfig E k) (d : ∀ i, LittleDiskConfig E (js i))
    (e : ∀ m, LittleDiskConfig E (ls m)) :
    (comp ls (comp js c d) e).1 =
      (comp (fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) c fun i ↦
        comp (fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩)) (d i) fun l ↦
          e (finSigmaFinEquiv ⟨i, l⟩)).1 ∘
        ((finSigmaFinEquiv (n := fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
          ((Equiv.sigmaCongrRight fun i ↦
            (finSigmaFinEquiv (n := fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
          ((Equiv.sigmaAssoc fun i l ↦ Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
          ((Equiv.sigmaCongrLeft (β := fun m ↦ Fin (ls m)) finSigmaFinEquiv).trans
          finSigmaFinEquiv)))).symm := by
  dsimp only [comp]
  rw [Equiv.eq_comp_symm]
  funext x
  obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk,
    Equiv.sigmaCongrLeft_apply]
  repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrRight_apply] |
    rw [Equiv.sigmaCongrLeft_apply])
  ext <;> simp only [LittleDisk.comp, smul_add, smul_smul, add_assoc, mul_assoc]

/-- Composition with a reordered configuration in the outer place. -/
theorem comp_relabel_left {k k' : ℕ} (e : Fin k ≃ Fin k') (js : Fin k' → ℕ)
    (c : LittleDiskConfig E k) (d : ∀ i, LittleDiskConfig E (js i)) :
    (comp js ⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩ d).1 =
      (comp (fun i ↦ js (e i)) c fun i ↦ d (e i)).1 ∘ (finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongrLeft (β := fun i ↦ Fin (js i)) e).trans finSigmaFinEquiv)).symm := by
  dsimp only [comp]
  rw [Equiv.eq_comp_symm]
  funext x
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])

/-- Composition with reordered configurations in the inner places. -/
theorem comp_relabel_right {k : ℕ} (js js' : Fin k → ℕ) (τ : ∀ i, Fin (js i) ≃ Fin (js' i))
    (c : LittleDiskConfig E k) (d : ∀ i, LittleDiskConfig E (js i)) :
    (comp js' c fun i ↦ ⟨(d i).1 ∘ (τ i).symm,
        (d i).2.comp_of_injective (τ i).symm.injective⟩).1 =
      (comp js c d).1 ∘ (finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongrRight τ).trans finSigmaFinEquiv)).symm := by
  dsimp only [comp]
  rw [Equiv.eq_comp_symm]
  funext x
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  have key : ∀ (Y : Σ i, Fin (js' i)) (X : Σ i, Fin (js i)) i' l', Y = ⟨i', τ i' l'⟩ →
      X = ⟨i', l'⟩ → (c.1 Y.1).comp ((d Y.1).1 ((τ Y.1).symm Y.2)) =
        (c.1 X.1).comp ((d X.1).1 X.2) := by
    rintro _ _ i' l' rfl rfl
    simp only [Equiv.symm_apply_apply]
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact key _ _ i l (by simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply])
    (by simp only [Equiv.symm_apply_apply])

end Laws

end LittleDiskConfig

end Operad

end
