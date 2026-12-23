/-
Resolutions of finite-dimensional modules from those of layers.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.LowFinite
import Canon.Lemmas.FloerLinks.Homology.ResolvableGlue
import Canon.Lemmas.FloerLinks.Webster.InducedOuter
import Canon.Lemmas.GradedModule.InduceAdjunction
import Canon.Lemmas.GradedModule.InduceFinite

/-!
# Devissage along layers

Let finitely many maps `φ i` of graded algebras into `E` have right splittings, let their units
generate the unit ideal, and let `φ j 1 * y * φ i 1` lie, modulo what kills the modules of the
layer `i`, in the image of `φ i` for `j = i` and be zero for the other layers of at least the rank
of `i`. Then a finite-dimensional module over `E` is glued from modules induced from the layers,
so it has resolutions of slope `s` as soon as the modules of the layers have them.

## Main results

* `FloerLinks.Webster.OneRed.isResolvable_induce`: induction keeps resolutions.
* `FloerLinks.Webster.OneRed.exists_forall_isResolvable`: the devissage.
-/

noncomputable section

universe u v w

open CategoryTheory Limits GradedModuleCatB

open scoped Classical

namespace FloerLinks.Webster.OneRed

variable {k : Type v} [Field k] {E : Type u} [Ring E] [Algebra k E] {ℰ : ℤ → Submodule k E}
  [GradedAlgebra ℰ]

omit [Algebra k E] [GradedAlgebra ℰ] in
/-- A surjective map of graded modules is an epimorphism. -/
theorem epi_hom_of_surjective {σ : Type*} [SetLike σ E] [AddSubgroupClass σ E] {𝒜 : ℤ → σ}
    [GradedRing 𝒜] {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) (hf : Function.Surjective f.1) :
    Epi f :=
  ⟨fun _ _ hg => hom_ext_apply fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun t : M ⟶ _ => t.1 x) hg⟩

omit [Algebra k E] [GradedAlgebra ℰ] in
/-- An injective map of graded modules is a monomorphism. -/
theorem mono_hom_of_injective {σ : Type*} [SetLike σ E] [AddSubgroupClass σ E] {𝒜 : ℤ → σ}
    [GradedRing 𝒜] {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) (hf : Function.Injective f.1) :
    Mono f :=
  ⟨fun _ _ hg => hom_ext_apply fun x => hf (congrArg (fun t : _ ⟶ N => t.1 x) hg)⟩

/-- A submodule of a module of finite dimension has finite dimension. -/
theorem isFiniteDimensional_of_hom_injective {M N : GradedModuleCatB ℰ} (f : M ⟶ N)
    (hf : Function.Injective f.1) (hN : isFiniteDimensional k ℰ N) :
    isFiniteDimensional k ℰ M := by
  let _ : Module k M := Module.compHom M (algebraMap k E)
  let _ : Module k N := Module.compHom N (algebraMap k E)
  have : Module.Finite k N := hN
  let g : M.carrier →ₗ[k] N.carrier :=
    ⟨⟨f.1, map_add f.1⟩, fun r x => map_smul f.1 (algebraMap k E r) x⟩
  exact Module.Finite.of_injective g hf

/-- A quotient of a module of finite dimension has finite dimension. -/
theorem isFiniteDimensional_of_hom_surjective {M N : GradedModuleCatB ℰ} (f : M ⟶ N)
    (hf : Function.Surjective f.1) (hM : isFiniteDimensional k ℰ M) :
    isFiniteDimensional k ℰ N := by
  let _ : Module k M := Module.compHom M (algebraMap k E)
  let _ : Module k N := Module.compHom N (algebraMap k E)
  have : Module.Finite k M := hM
  let g : M.carrier →ₗ[k] N.carrier :=
    ⟨⟨f.1, map_add f.1⟩, fun r x => map_smul f.1 (algebraMap k E r) x⟩
  exact Module.Finite.of_surjective g hf

section One

variable {L : Type u} [Ring L] [Algebra k L] {ℒ : ℤ → Submodule k L} [GradedAlgebra ℒ]
  {φ : L →ₙ+* E} (hφ : ∀ n, ∀ a ∈ ℒ n, φ a ∈ ℰ n) {κ : Type w} {u : κ → E}
  {c : E →+ κ →₀ L}

include hφ in
/-- A right splitting by elements of degree at least `-b` makes induction lower degrees by at
most `b`. -/
theorem deg_induce_eq_bot (h : IsRightSplit φ u c) {b : ℤ}
    (hu : ∀ j, ∃ d, -b ≤ d ∧ u j ∈ ℰ d) {M : GradedModuleCatB ℒ} {m : ℤ}
    (hM : ∀ j ≤ m, M.deg j = ⊥) {n : ℤ} (hn : n ≤ m - b) :
    ((induce φ hφ).obj M).deg n = ⊥ := by
  obtain ⟨F, -, hsum⟩ := exists_induceCoord h M
  let N := (induce φ hφ).obj M
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => ?_
  have hzero : ∀ j x, GradedModule.component N.isInternal n (induceMk φ M (u j) x : N) = 0 := by
    intro j x
    induction x using GradedModule.induction_of_isInternal M.isInternal with
    | zero => rw [induceMk_zero_right]; exact map_zero _
    | homogeneous l x hx =>
      obtain ⟨d, hd, hud⟩ := hu j
      rcases le_or_gt l m with hl | hl
      · rw [hM l hl, AddSubgroup.mem_bot] at hx
        rw [hx, induceMk_zero_right]
        exact map_zero _
      · exact GradedModule.component_of_mem_ne N.isInternal (n := d + l)
          (GradedModule.mk_tmul_mem_quotientTensorDeg ℰ (induceRel φ M) hud hx) (by omega)
    | add x y hx hy =>
      rw [induceMk_add_right]
      exact (map_add _ _ _).trans (by rw [hx, hy, add_zero])
  have hy' := hsum y
  rw [← GradedModule.component_of_mem N.isInternal hy, ← hy']
  exact (map_sum (GradedModule.component N.isInternal n) _ _).trans
    (Finset.sum_eq_zero fun j _ => hzero j _)

include hφ in
/-- A right splitting by finitely many elements keeps finite dimension. -/
theorem isFiniteDimensional_induce_of_isRightSplit [Fintype κ] (h : IsRightSplit φ u c)
    (hk : ∀ (r : k) (a : L), φ (r • a) = r • φ a) {M : GradedModuleCatB ℒ}
    (hM : isFiniteDimensional k ℒ M) :
    isFiniteDimensional k ℰ ((induce φ hφ).obj M) := by
  obtain ⟨F, -, hsum⟩ := exists_induceCoord h M
  let : Module k M := Module.compHom M (algebraMap k L)
  have : Module.Finite k M := hM
  let N := ((induce φ hφ).obj M).carrier
  let : Module k N := Module.compHom N (algebraMap k E)
  let f : (κ → M) →ₗ[k] N :=
    { toFun := fun x => ∑ j, (induceMk φ M (u j) (x j) : N)
      map_add' := fun x y => (Finset.sum_congr (M := N) rfl fun j _ =>
        induceMk_add_right φ M (u j) (x j) (y j)).trans Finset.sum_add_distrib
      map_smul' := fun r x => by
        show _ = algebraMap k E r • ∑ j, (induceMk φ M (u j) (x j) : N)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => induceMk_algebraMap_smul φ hk M r (u j) (x j) }
  exact Module.Finite.of_surjective f fun y => ⟨fun j => F y j, by
    conv_rhs => rw [← hsum y]
    exact (Finsupp.sum_fintype _ _ fun j => induceMk_zero_right φ M (u j)).symm⟩

include hφ in
/-- Induction along a map with a right splitting keeps resolutions, with bounds lower by `b`. -/
theorem isResolvable_induce (h : IsRightSplit φ u c)
    (hk : ∀ (r : k) (a : L), φ (r • a) = r • φ a) {b : ℤ}
    (hu : ∀ j, ∃ d, -b ≤ d ∧ u j ∈ ℰ d) {s m : ℤ} {W : GradedModuleCatB ℒ}
    (hW : IsResolvable (IsLowFinite ℒ) s m W) :
    IsResolvable (IsLowFinite ℰ) s (m - b) ((induce φ hφ).obj W) := by
  obtain ⟨S, hSW, hS⟩ := hW
  refine ⟨fun n Y => ∃ V, S (n + b) V ∧ Nonempty ((induce φ hφ).obj V ≅ Y),
    ⟨W, by rwa [sub_add_cancel], ⟨Iso.refl _⟩⟩, ?_⟩
  rintro n Y ⟨V, hV, ⟨e⟩⟩
  obtain ⟨P, π, hP, ⟨hfin, hlow⟩, hπ, hker⟩ := hS _ V hV
  have hsurj : Function.Surjective π.1 := surjective_of_epi_hom π
  let adj := induceRestrictAdjunction φ hφ hk
  have : (restrict φ hφ).PreservesEpimorphisms := ⟨fun {X Y} f _ => by
    refine epi_hom_of_surjective _ fun y => ?_
    obtain ⟨x, hx⟩ := surjective_of_epi_hom f y.1
    exact ⟨⟨φ 1 • x, by
      show φ 1 • φ 1 • x = φ 1 • x
      rw [← mul_smul, ← map_mul, one_mul]⟩, Subtype.ext (by
        show f.1 (φ 1 • x) = y.1
        rw [map_smul, hx]
        exact y.2)⟩⟩
  have : Projective ((induce φ hφ).obj P) := adj.map_projective P hP
  have : (induce φ hφ).IsLeftAdjoint := adj.isLeftAdjoint
  have : Epi ((induce φ hφ).map π) := (induce φ hφ).map_epi π
  refine ⟨(induce φ hφ).obj P, (induce φ hφ).map π ≫ e.hom, inferInstance,
    ⟨by have : Module.Finite L P := hfin; exact finite_induce φ P,
      fun j hj => deg_induce_eq_bot hφ h hu hlow (by omega)⟩, inferInstance, kernel π, ?_, ?_⟩
  · rwa [show n + s + b = n + b + s by ring]
  · have hex : Function.Exact (kernel.ι π).1 π.1 := fun x => ⟨fun hx => by
      have hl := kernel.lift_ι π (kernelι π) (kernelι_comp π)
      exact ⟨(kernel.lift π (kernelι π) (kernelι_comp π)).1 ⟨x, hx⟩,
        congrArg (fun g : kernelObj π ⟶ P => g.1 ⟨x, hx⟩) hl⟩, by
      rintro ⟨z, rfl⟩
      exact congrArg (fun g : kernel π ⟶ V => g.1 z) (kernel.condition π)⟩
    let l : (induce φ hφ).obj (kernel π) ⟶ kernel ((induce φ hφ).map π ≫ e.hom) :=
      kernel.lift _ ((induce φ hφ).map (kernel.ι π)) (by
        rw [← Category.assoc, ← Functor.map_comp, kernel.condition]
        simp)
    have hl : l ≫ kernel.ι _ = (induce φ hφ).map (kernel.ι π) := kernel.lift_ι _ _ _
    have hlapp : ∀ x, (kernel.ι ((induce φ hφ).map π ≫ e.hom)).1 (l.1 x) =
        ((induce φ hφ).map (kernel.ι π)).1 x :=
      fun x => congrArg (fun g : (induce φ hφ).obj (kernel π) ⟶ (induce φ hφ).obj P => g.1 x) hl
    have : Mono l := mono_hom_of_injective _ fun x y hxy =>
      injective_induce hφ h (kernel.ι π) (injective_of_mono _) (by
        rw [← hlapp, ← hlapp, hxy])
    have : Epi l := epi_hom_of_surjective _ fun y => by
      have hy : ((induce φ hφ).map π).1
          ((kernel.ι ((induce φ hφ).map π ≫ e.hom)).1 y) = 0 := by
        have h0 := congrArg (fun g : _ ⟶ Y => g.1 y)
          (kernel.condition ((induce φ hφ).map π ≫ e.hom))
        have h1 := congrArg e.inv.1 h0
        rw [show ((0 : kernel ((induce φ hφ).map π ≫ e.hom) ⟶ Y).1 y) = 0 from rfl, map_zero] at h1
        exact Eq.trans (congrArg
          (fun g : (induce φ hφ).obj V ⟶ (induce φ hφ).obj V => g.1 _) e.hom_inv_id).symm h1
      obtain ⟨x, hx⟩ := (exact_induce hφ h (kernel.ι π) π hex _).1 hy
      exact ⟨x, injective_of_mono (kernel.ι _) ((hlapp x).trans hx)⟩
    have : IsIso l := isIso_of_mono_of_epi l
    exact ⟨asIso l⟩

end One

section Layers

variable {ι : Type*} [Fintype ι] (rank : ι → ℕ) {L : ι → Type u} [∀ i, Ring (L i)]
  [∀ i, Algebra k (L i)] {ℒ : ∀ i, ℤ → Submodule k (L i)} [∀ i, GradedAlgebra (ℒ i)]
  (φ : ∀ i, L i →ₙ+* E) {κ : ι → Type w} [∀ i, Fintype (κ i)] {u : ∀ i, κ i → E}
  {c : ∀ i, E →+ κ i →₀ L i} (killed : ∀ i, Set (L i))

/-- **Devissage along layers.** -/
theorem exists_forall_isResolvable (hφ : ∀ i n, ∀ a ∈ ℒ i n, φ i a ∈ ℰ n)
    (hk : ∀ i (r : k) (a : L i), φ i (r • a) = r • φ i a)
    (h1 : (1 : E) ∈ AddSubgroup.closure {z | ∃ j b b', z = b * φ j 1 * b'})
    (hsplit : ∀ i, IsRightSplit (φ i) (u i) (c i)) (hu : ∀ i j, ∃ d, u i j ∈ ℰ d)
    (hgen : ∀ i j, rank i ≤ rank j → ∀ y, ∃ a,
      φ j 1 * y * φ i 1 - φ i a ∈
        AddSubgroup.closure {z | ∃ b, ∃ q ∈ killed i, z = b * φ i q} ∧ (j ≠ i → a = 0))
    (hkill : ∀ i, ∀ q ∈ killed i, φ i q ∈
      AddSubgroup.closure {z | ∃ j b b', rank i < rank j ∧ z = b * φ j 1 * b'})
    {s : ℤ} (hlayer : ∀ i, ∃ c₀ : ℤ, ∀ (m : ℤ) (W : GradedModuleCatB (ℒ i)),
      isFiniteDimensional k (ℒ i) W → (∀ q ∈ killed i, ∀ x : W, q • x = 0) →
        (∀ j ≤ m, W.deg j = ⊥) → IsResolvable (IsLowFinite (ℒ i)) s (m - c₀) W) :
    ∃ c₀ : ℤ, ∀ (m : ℤ) (N : GradedModuleCatB ℰ), isFiniteDimensional k ℰ N →
      (∀ j ≤ m, N.deg j = ⊥) → IsResolvable (IsLowFinite ℰ) s (m - c₀) N := by
  suffices h : ∀ S : Finset ι, (∀ i ∈ S, ∀ j, rank j < rank i → j ∈ S) →
      ∃ c₀ : ℤ, ∀ (m : ℤ) (N : GradedModuleCatB ℰ), isFiniteDimensional k ℰ N →
        (∀ j ∉ S, ∀ x : N, φ j 1 • x = 0) → (∀ j ≤ m, N.deg j = ⊥) →
          IsResolvable (IsLowFinite ℰ) s (m - c₀) N by
    obtain ⟨c₀, hc⟩ := h Finset.univ fun _ _ _ _ => Finset.mem_univ _
    exact ⟨c₀, fun m N hN hm => hc m N hN (fun j hj => absurd (Finset.mem_univ j) hj) hm⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, fun m N _ hsupp _ => isResolvable_of_isZero isLowFinite_of_isZero _ ?_⟩
      refine (IsZero.iff_id_eq_zero N).2 (hom_ext_apply fun x => ?_)
      show x = 0
      have hz : ∀ z ∈ AddSubgroup.closure {z | ∃ j b b', z = b * φ j 1 * b'}, z • x = 0 :=
        fun z hz => by
        induction hz using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨j, b₁, b₂, rfl⟩ := hz
          rw [mul_smul, mul_smul, hsupp j (Finset.notMem_empty j), smul_zero]
        | zero => exact zero_smul E x
        | add y z _ _ hy hz => rw [add_smul, hy, hz, add_zero]
        | neg y _ hy => rw [neg_smul, hy, neg_zero]
      exact (one_smul E x).symm.trans (hz 1 h1)
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image rank hne
    obtain ⟨c', hc'⟩ := ih (S.erase i) (Finset.erase_ssubset hi) fun j hj l hl => by
      have hjS := Finset.mem_of_mem_erase hj
      refine Finset.mem_erase.2 ⟨?_, hS j hjS l hl⟩
      rintro rfl
      exact absurd (hmax j hjS) (by omega)
    obtain ⟨cW, hW⟩ := hlayer i
    choose d hd using hu i
    let b : ℤ := ∑ j, |d j|
    have hb : ∀ j, ∃ e, -b ≤ e ∧ u i j ∈ ℰ e := fun j => ⟨d j, by
      have h₁ : |d j| ≤ b := Finset.single_le_sum (fun l _ => abs_nonneg (d l)) (Finset.mem_univ j)
      have h₂ := neg_abs_le (d j)
      omega, hd j⟩
    refine ⟨max (max (b + cW) (b + c' + s)) c', fun m N hN hsupp hm => ?_⟩
    let W := (restrict (φ i) (hφ i)).obj N
    let M := (induce (φ i) (hφ i)).obj W
    let ε : M ⟶ N := induceLiftHom (φ i) (hφ i) (𝟙 W)
    have hWfd := isFiniteDimensional_restrict (φ i) (hφ i) (hk i) N hN
    have hrank : ∀ j, j ∉ S → rank i ≤ rank j := fun j hj =>
      le_of_not_gt fun hlt => hj (hS i hi j hlt)
    have hWkill : ∀ q ∈ killed i, ∀ x : W, q • x = 0 := fun q hq x => Subtype.ext (by
      show φ i q • (x.1 : N) = 0
      have hz := hkill i q hq
      generalize φ i q = z at hz ⊢
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨j, b₁, b₂, hj, rfl⟩ := hz
        rw [mul_smul, mul_smul, hsupp j (fun hjS => absurd (hmax j hjS) (by omega)), smul_zero]
      | zero => exact zero_smul E _
      | add y z _ _ hy hz => rw [add_smul, hy, hz, add_zero]
      | neg y _ hy => rw [neg_smul, hy, neg_zero])
    have hmk : ∀ j, rank i ≤ rank j → ∀ (y : E) (x : W), ∃ w : W,
        φ j 1 • (induceMk (φ i) W y x : M) = induceMk (φ i) W 1 w ∧ (j ≠ i → w = 0) := by
      intro j hj y x
      obtain ⟨a, ha, ha0⟩ := hgen i j hj y
      refine ⟨a • x, ?_, fun hne => by rw [ha0 hne, zero_smul]⟩
      have hz : ∀ z ∈ AddSubgroup.closure {z | ∃ b, ∃ q ∈ killed i, z = b * φ i q},
          induceMk (φ i) W z x = 0 := fun z hz => by
        induction hz using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨b₁, q, hq, rfl⟩ := hz
          rw [induceMk_mul_map, hWkill q hq, induceMk_zero_right]
        | zero => exact (induceMk_eq_smul (φ i) W 0 x).trans (zero_smul E _)
        | add z z' _ _ h h' => rw [induceMk_add_left, h, h', add_zero]
        | neg z _ h =>
          rw [induceMk_eq_smul, neg_smul, ← induceMk_eq_smul, h, neg_zero]
      show φ j 1 • induceMk (φ i) W y x = _
      rw [smul_induceMk, show induceMk (φ i) W (φ j 1 * y) x =
          induceMk (φ i) W (φ j 1 * y * φ i 1) x by rw [induceMk_mul_map, one_smul],
        ← sub_add_cancel (φ j 1 * y * φ i 1) (φ i a), induceMk_add_left, hz _ ha, zero_add,
        ← one_mul (φ i a), induceMk_mul_map]
    have hMout : ∀ j, j ∉ S → ∀ z : M, φ j 1 • z = 0 := by
      intro j hj z
      refine induce_induction (φ i) W (motive := fun z => φ j 1 • z = 0) (smul_zero _)
        (fun y y' hy hy' => by rw [smul_add, hy, hy', add_zero]) (fun y x => ?_) z
      obtain ⟨w, hw, hw0⟩ := hmk j (hrank j hj) y x
      exact hw.trans (by rw [hw0 (fun h => hj (h ▸ hi)), induceMk_zero_right])
    have hMi : ∀ z : M, ∃ w : W, φ i 1 • z = (induceMk (φ i) W 1 w : M) := by
      refine induce_induction (φ i) W
        (motive := fun z => ∃ w : W, φ i 1 • z = induceMk (φ i) W 1 w)
        ⟨0, by rw [smul_zero, induceMk_zero_right]⟩ ?_ fun y x =>
          (hmk i le_rfl y x).imp fun _ h => h.1
      rintro y y' ⟨w, hy⟩ ⟨w', hy'⟩
      exact ⟨w + w', by rw [smul_add, hy, hy', induceMk_add_right]⟩
    have hε : ∀ w : W, ε.1 (induceMk (φ i) W 1 w) = (w.1 : N) := fun w =>
      (induceLiftHom_mk (φ i) (hφ i) (𝟙 W) 1 w).trans (one_smul E (w.1 : N))
    have hMfd : isFiniteDimensional k ℰ M :=
      isFiniteDimensional_induce_of_isRightSplit (hφ i) (hsplit i) (hk i) hWfd
    have hMlow : ∀ j ≤ m - b, M.deg j = ⊥ := fun j hj =>
      deg_induce_eq_bot (hφ i) (hsplit i) hb (M := W)
        (fun l hl => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (by
          have hx' : (x.1 : N) ∈ N.deg l := hx
          rw [hm l hl, AddSubgroup.mem_bot] at hx'
          exact hx')) hj
    have hM : IsResolvable (IsLowFinite ℰ) s (m - cW - b) M :=
      isResolvable_induce (hφ i) (hsplit i) (hk i) hb
        (hW m W hWfd hWkill fun l hl => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
          Subtype.ext (by
            have hx' : (x.1 : N) ∈ N.deg l := hx
            rw [hm l hl, AddSubgroup.mem_bot] at hx'
            exact hx'))
    have hK : IsResolvable (IsLowFinite ℰ) s (m - b - c') (kernelObj ε) := by
      refine hc' (m - b) _
        (isFiniteDimensional_of_hom_injective (kernelι ε) Subtype.val_injective hMfd)
        (fun j hj x => Subtype.ext ?_)
        fun l hl => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (by
          have hx' : x.1 ∈ M.deg l := hx
          rw [hMlow l hl, AddSubgroup.mem_bot] at hx'
          exact hx')
      show φ j 1 • x.1 = 0
      by_cases hjS : j ∈ S
      · obtain rfl : j = i := by
          by_contra hne
          exact hj (Finset.mem_erase.2 ⟨hne, hjS⟩)
        obtain ⟨w, hw⟩ := hMi x.1
        have hx0 : ε.1 x.1 = 0 := x.2
        have h0 : (w.1 : N) = 0 := by rw [← hε, ← hw, map_smul, hx0, smul_zero]
        rw [hw, show w = 0 from Subtype.ext h0, induceMk_zero_right]
        rfl
      · exact hMout j hjS x.1
    have hC : IsResolvable (IsLowFinite ℰ) s (m - c') (cokernelObj ε) := by
      refine hc' m _
        (isFiniteDimensional_of_hom_surjective (cokernelπ ε) (Submodule.mkQ_surjective _) hN)
        (fun j hj y => ?_)
        fun l hl => (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => ?_
      · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
        show φ j 1 • (cokernelπ ε).1 x = 0
        rw [← map_smul, cokernelπ_apply_eq_zero_iff]
        by_cases hjS : j ∈ S
        · obtain rfl : j = i := by
            by_contra hne
            exact hj (Finset.mem_erase.2 ⟨hne, hjS⟩)
          exact ⟨_, hε ⟨φ j 1 • x, show φ j 1 • φ j 1 • x = φ j 1 • x by
            rw [← mul_smul, ← map_mul, one_mul]⟩⟩
        · exact ⟨0, by rw [map_zero, hsupp j hjS]⟩
      · obtain ⟨x, hx, rfl⟩ := hy
        rw [hm l hl] at hx
        have hx0 : x = 0 := (AddSubgroup.mem_bot).1 hx
        rw [hx0]
        exact map_zero _
    let m' := m - max (max (b + cW) (b + c' + s)) c'
    let π : N ⟶ cokernelObj ε := cokernelπ ε
    let g : M ⟶ kernelObj π :=
      ofLinearMap (ε.1.codRestrict (LinearMap.ker π.1) fun x => LinearMap.mem_ker.2
        ((cokernelπ_apply_eq_zero_iff ε _).2 ⟨x, rfl⟩)) fun l x hx => ε.2 l x hx
    have : Epi g := epi_hom_of_surjective g fun y => by
      obtain ⟨x, hx⟩ := (cokernelπ_apply_eq_zero_iff ε y.1).1 y.2
      exact ⟨x, Subtype.ext hx⟩
    have : Mono (kernelι π) := mono_hom_of_injective _ Subtype.val_injective
    have : Epi π := epi_hom_of_surjective _ (Submodule.mkQ_surjective _)
    have hker : IsResolvable (IsLowFinite ℰ) s (m' + s) (kernel g) := by
      have e : kernelObj ε ≅ kernel g :=
        (IsLimit.conePointUniqueUpToIso (kernelIsLimit ε) (kernelIsKernel ε)) ≪≫
          kernelIsoOfEq (show ε = g ≫ kernelι π from hom_ext_apply fun _ => rfl) ≪≫
          kernelCompMono g (kernelι π)
      obtain ⟨S₀, hS₀, hcov⟩ := hK.anti isLowFinite_anti (m' := m' + s) (by omega)
      refine ⟨fun n X => S₀ n X ∨ ∃ X', S₀ n X' ∧ Nonempty (X' ≅ X),
        Or.inr ⟨_, hS₀, ⟨e⟩⟩, ?_⟩
      rintro n X (hX | ⟨X', hX', ⟨e'⟩⟩)
      · obtain ⟨P, p, h₁, h₂, h₃, h₄⟩ := hcov n X hX
        exact ⟨P, p, h₁, h₂, h₃, Or.inl h₄⟩
      · obtain ⟨P, p, h₁, h₂, h₃, h₄⟩ := hcov n X' hX'
        exact ⟨P, p ≫ e'.hom, h₁, h₂, inferInstance,
          Or.inr ⟨_, h₄, ⟨(kernelCompMono p e'.hom).symm⟩⟩⟩
    have hI : IsResolvable (IsLowFinite ℰ) s m' (kernelObj π) :=
      isResolvable_of_epi isLowFinite_biprod isLowFinite_of_isZero g
        (hM.anti isLowFinite_anti (by omega)) hker
    have hT : (ShortComplex.mk (kernelι π) π (kernelι_comp π)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsLimit π) }
    exact isResolvable_of_shortExact isLowFinite_biprod hT hI
      (hC.anti isLowFinite_anti (by omega))

end Layers

end FloerLinks.Webster.OneRed

end
