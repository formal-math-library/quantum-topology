/-
Cocycles on a space with handles of index one: free extension from a germ.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.VanKampenCollar

/-!
# Free extension of cocycles along finitely many paths

A family of paths in a set `S` with ends in a subset `A` is a cocycle basis of `(S, A)` if the
cocycles on `A`, with arbitrary values on the paths, extend to `S` in one way on the paths with
ends in `A`.  A space that is covered by an open set `V`, into which `A` is an equivalence of
fundamental groupoids, and by disjoint simply connected handles, each of which meets `V` in two
simply connected sides, has one with a path through each handle: this is the fundamental groupoid
of handles of index one.

## Main definitions

* `FarFloer.FibredDetection.IsCocycleBasis`
* `FarFloer.FibredDetection.IsHandleCover`

## Main results

* `FarFloer.FibredDetection.IsHandleCover.exists_isCocycleBasis`
* `FarFloer.FibredDetection.IsCocycleBasis.of_subtype`
* `FarFloer.FibredDetection.IsCocycleBasis.of_onto`
-/

open Set Topology unitInterval VanKampen

noncomputable section

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X]

/-- Paths in `S` with ends in `A` along which the cocycles of `A` extend freely to `S`. -/
structure IsCocycleBasis (S A : Set X) {ι : Type*} {a b : ι → X} (e : ∀ i, Path (a i) (b i)) :
    Prop where
  /-- The paths are in `S`. -/
  mem : ∀ i t, e i t ∈ S
  /-- Their ends are in `A`. -/
  ends : ∀ i, a i ∈ A ∧ b i ∈ A
  /-- Every point of `S` is joined to `A`. -/
  joined : ∀ x ∈ S, ∃ y ∈ A, JoinedIn S x y
  /-- A cocycle on `A` extends, with any values on the paths. -/
  exists_extension : ∀ {H : Type} [Group H] (Φ : ∀ x y : X, Path x y → H), IsCocycleOn A Φ →
    ∀ g : ι → H, ∃ Ψ : ∀ x y : X, Path x y → H, IsCocycleOn S Ψ ∧
      (∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A) → Ψ _ _ p = Φ _ _ p) ∧
      ∀ i, Ψ _ _ (e i) = g i
  /-- The values on `A` and on the paths determine those on all paths with ends in `A`. -/
  eq_of_eq : ∀ {H : Type} [Group H] (Ψ Ψ' : ∀ x y : X, Path x y → H), IsCocycleOn S Ψ →
    IsCocycleOn S Ψ' →
    (∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A) → Ψ _ _ p = Ψ' _ _ p) →
    (∀ i, Ψ _ _ (e i) = Ψ' _ _ (e i)) →
    ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ S) → x ∈ A → y ∈ A → Ψ _ _ p = Ψ' _ _ p

/-- Disjoint handles, each meeting the base in two sides. -/
structure IsHandleCover {ι : Type*} (V : Set X) (O : ι → Set X) (side : ι → Bool → Set X) :
    Prop where
  /-- The base is open. -/
  isOpen_base : IsOpen V
  /-- The handles are open. -/
  isOpen_handle : ∀ i, IsOpen (O i)
  /-- The sides are open. -/
  isOpen_side : ∀ i k, IsOpen (side i k)
  /-- The base and the handles cover the space. -/
  cover : ∀ x, x ∈ V ∨ ∃ i, x ∈ O i
  /-- The handles are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (O i) (O j)
  /-- So are the sides of each handle. -/
  disjoint_side : ∀ i, Disjoint (side i true) (side i false)
  /-- The sides are the trace of the base on the handle. -/
  inter_eq : ∀ i, O i ∩ V = side i true ∪ side i false
  /-- A handle is simply connected. -/
  simplyConnected_handle : ∀ i, SimplyConnectedSpace ↥(O i)
  /-- So is each side. -/
  simplyConnected_side : ∀ i k, SimplyConnectedSpace ↥(side i k)

variable {H : Type*} [Group H]

/-- A cocycle on `S` has one value on the paths of a simply connected subset with given ends. -/
theorem cocycle_eq_of_simplyConnected {S T : Set X} {Φ : ∀ x y : X, Path x y → H}
    (hΦ : IsCocycleOn S Φ) (hT : T ⊆ S) [SimplyConnectedSpace ↥T] {x y : X} {p q : Path x y}
    (hp : ∀ t, p t ∈ T) (hq : ∀ t, q t ∈ T) : Φ _ _ p = Φ _ _ q := by
  rw [congr_of_forall_eq Φ p ((p.subtypeMk hp).map continuous_subtype_val) fun t => rfl,
    congr_of_forall_eq Φ q ((q.subtypeMk hq).map continuous_subtype_val) fun t => rfl]
  exact hΦ.map_eq ⟨Subtype.val, continuous_subtype_val⟩ (fun z => hT z.2) (p.subtypeMk hp)
    (q.subtypeMk hq)

/-- A cocycle on a subspace gives one on the paths of the space inside the subset. -/
theorem exists_cocycle_of_subtype {S : Set X} {Θ : ∀ x y : S, Path x y → H}
    (hΘ : IsCocycleOn univ Θ) : ∃ Ψ : ∀ x y : X, Path x y → H, IsCocycleOn S Ψ ∧
      ∀ {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ S), Ψ _ _ p = Θ _ _ (p.subtypeMk hp) := by
  classical
  let Ψ : ∀ x y : X, Path x y → H := fun _ _ p =>
    if hp : ∀ t, p t ∈ S then Θ _ _ (p.subtypeMk hp) else 1
  have hΨ : ∀ {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ S),
      Ψ _ _ p = Θ _ _ (p.subtypeMk hp) := fun p hp => dif_pos hp
  refine ⟨Ψ, ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩, hΨ⟩
  · rw [hΨ _ (Path.trans_mem hp hq), hΨ p hp, hΨ q hq, Path.subtypeMk_trans p q hp hq]
    exact hΘ.1 _ _ (fun _ => trivial) fun _ => trivial
  · rw [hΨ p hp, hΨ q hq]
    exact hΘ.2 _ _ (fun _ => trivial) (fun _ => trivial) (Path.Homotopic.of_forall_eq
      (fun _ => rfl) (fun _ => rfl)
      (hpq.map ⟨fun x => (⟨x, trivial⟩ : (univ : Set S)), by fun_prop⟩))

/-- A cocycle on a simply connected set has a potential that is one at a given point. -/
theorem exists_potential {T : Set X} [SimplyConnectedSpace ↥T] {Φ : ∀ x y : X, Path x y → H}
    (hΦ : IsCocycleOn T Φ) (c : X) :
    ∃ f : X → H, f c = 1 ∧
      ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ T) → Φ _ _ p = (f x)⁻¹ * f y := by
  obtain ⟨u, hu⟩ := hΦ.exists_potential_of_loops fun {a} p hp => by
    have ha : a ∈ T := by simpa using hp 0
    rw [cocycle_eq_of_simplyConnected hΦ Subset.rfl (q := Path.refl a) hp (fun _ => ha),
      hΦ.refl ha]
  refine ⟨fun x => (u c)⁻¹ * u x, inv_mul_cancel _, fun p hp => ?_⟩
  rw [hu p hp]
  group

section Transfer

variable {S A : Set X} {ι : Type*} {a b : ι → S} {e : ∀ i, Path (a i) (b i)}

/-- A cocycle basis of a subspace is one of the subset. -/
theorem IsCocycleBasis.of_subtype (hAS : A ⊆ S)
    (he : IsCocycleBasis (univ : Set S) (Subtype.val ⁻¹' A) e) :
    IsCocycleBasis S A fun i => (e i).map continuous_subtype_val where
  mem i t := (e i t).2
  ends i := he.ends i
  joined x hx := by
    obtain ⟨y, hy, ⟨q, -⟩⟩ := he.joined ⟨x, hx⟩ trivial
    exact ⟨y, hy, q.map continuous_subtype_val, fun t => (q t).2⟩
  exists_extension {H} _ Φ hΦ g := by
    obtain ⟨Θ, hΘ, hΘA, hΘe⟩ := he.exists_extension _ (hΦ.comap continuous_subtype_val) g
    obtain ⟨Ψ, hΨ, hΨe⟩ := exists_cocycle_of_subtype hΘ
    refine ⟨Ψ, hΨ, fun p hp => ?_, fun i => ?_⟩
    · rw [hΨe p fun t => hAS (hp t), hΘA _ fun t => hp t]
      exact congr_of_forall_eq Φ _ _ fun t => rfl
    · rw [hΨe _ fun t => (e i t).2, ← hΘe i]
      exact congr_of_forall_eq Θ _ _ fun t => Subtype.ext rfl
  eq_of_eq {H} _ Ψ Ψ' hΨ hΨ' hA hie {x y} p hp hx hy := by
    have key := he.eq_of_eq _ _ ((hΨ.comap continuous_subtype_val).mono fun z _ => z.2)
      ((hΨ'.comap continuous_subtype_val).mono fun z _ => z.2) (fun q hq => hA _ fun t => hq t)
      hie (p.subtypeMk hp) (fun _ => trivial) hx hy
    exact key

end Transfer

/-- A cocycle basis for a germ is one for every larger germ into which it is onto. -/
theorem IsCocycleBasis.of_onto {S A A' : Set X} {ι : Type*} {a b : ι → X}
    {e : ∀ i, Path (a i) (b i)} (he : IsCocycleBasis S A e) (h : IsGroupoidOnto A A')
    (hS : A' ⊆ S) : IsCocycleBasis S A' e where
  mem := he.mem
  ends i := ⟨h.subset (he.ends i).1, h.subset (he.ends i).2⟩
  joined x hx := by
    obtain ⟨y, hy, hxy⟩ := he.joined x hx
    exact ⟨y, h.subset hy, hxy⟩
  exists_extension {H} _ Φ hΦ g := by
    classical
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Φ (hΦ.mono h.subset) g
    choose c hc η hη using h.joined
    let u : X → H := fun x =>
      if hx : x ∈ A' then Ψ _ _ (η x hx) * (Φ _ _ (η x hx))⁻¹ else 1
    have hu : ∀ x ∈ A, u x = 1 := fun x hx => by
      simp only [u, dif_pos (h.subset hx)]
      rw [h.eq_of_eqOn (hΨ.mono hS) hΦ (fun q hq => hΨA q hq) hx (hc x _) _ (hη x _),
        mul_inv_cancel]
    refine ⟨_, hΨ.gauge u, fun {x y} p hp => ?_, fun i => ?_⟩
    · have hx : x ∈ A' := by simpa using hp 0
      have hy : y ∈ A' := by simpa using hp 1
      have key := h.eq_of_eqOn (hΨ.mono hS) hΦ (fun q hq => hΨA q hq) (hc x hx) (hc y hy) _
        (Path.trans_mem (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)))
      rw [(hΨ.mono hS).1 _ _ (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)),
        (hΨ.mono hS).1 _ _ hp (hη y hy), (hΨ.mono hS).symm _ (hη x hx),
        hΦ.1 _ _ (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)),
        hΦ.1 _ _ hp (hη y hy), hΦ.symm _ (hη x hx), inv_mul_eq_iff_eq_mul,
        ← eq_mul_inv_iff_mul_eq] at key
      simp only [u, dif_pos hx, dif_pos hy]
      rw [key]
      group
    · show (u (a i))⁻¹ * Ψ _ _ (e i) * u (b i) = g i
      rw [hu _ (he.ends i).1, hu _ (he.ends i).2, hΨe i]
      group
  eq_of_eq {H} _ Ψ Ψ' hΨ hΨ' hA hie {x y} p hp hx hy := by
    obtain ⟨x', hx', η, hη⟩ := h.joined x hx
    obtain ⟨y', hy', η', hη'⟩ := h.joined y hy
    have hηS : ∀ t, η t ∈ S := fun t => hS (hη t)
    have hη'S : ∀ t, η' t ∈ S := fun t => hS (hη' t)
    have key := he.eq_of_eq Ψ Ψ' hΨ hΨ' (fun q hq => hA q fun t => h.subset (hq t)) hie
      (η.symm.trans (p.trans η'))
      (Path.trans_mem (Path.symm_mem hηS) (Path.trans_mem hp hη'S)) hx' hy'
    rw [hΨ.1 _ _ (Path.symm_mem hηS) (Path.trans_mem hp hη'S), hΨ.1 _ _ hp hη'S, hΨ.symm _ hηS,
      hΨ'.1 _ _ (Path.symm_mem hηS) (Path.trans_mem hp hη'S), hΨ'.1 _ _ hp hη'S,
      hΨ'.symm _ hηS, hA η hη, hA η' hη'] at key
    exact mul_right_cancel (mul_left_cancel key)

variable {ι : Type*} {V A : Set X} {O : ι → Set X} {side : ι → Bool → Set X}

/-- **Handles of index one.** An equivalence into the base and one path through each handle. -/
theorem IsHandleCover.exists_isCocycleBasis (hC : IsHandleCover V O side)
    (hAV : IsGroupoidEquiv A V) :
    ∃ (a b : ι → X) (e : ∀ i, Path (a i) (b i)), IsCocycleBasis univ A e := by
  classical
  have hpc : ∀ {T : Set X}, SimplyConnectedSpace ↥T → IsPathConnected T := fun {T} h =>
    isPathConnected_iff_pathConnectedSpace.2 inferInstance
  choose c hc using fun i k => (hpc (hC.simplyConnected_side i k)).nonempty
  have hside : ∀ i k, side i k ⊆ O i ∩ V := fun i k => by
    rw [hC.inter_eq]
    cases k
    exacts [subset_union_right, subset_union_left]
  have huniq : ∀ {x i j}, x ∈ O i → x ∈ O j → i = j := fun {x i j} hi hj => by
    by_contra h
    exact Set.disjoint_left.1 (hC.disjoint i j h) hi hj
  have hjoin : ∀ i, ∀ x ∈ O i, JoinedIn (O i) (c i true) x := fun i x hx =>
    (hpc (hC.simplyConnected_handle i)).joinedIn _ (hside i true (hc i true)).1 x hx
  let cross : ∀ i, Path (c i true) (c i false) := fun i =>
    (hjoin i _ (hside i false (hc i false)).1).somePath
  have hcross : ∀ i t, cross i t ∈ O i := fun i =>
    (hjoin i _ (hside i false (hc i false)).1).somePath_mem
  choose π hπA τ hτV using fun x : V => hAV.joined x x.2
  let cV : ι → Bool → V := fun i k => ⟨c i k, (hside i k (hc i k)).2⟩
  let e : ∀ i, Path (π (cV i true)) (π (cV i false)) := fun i =>
    (τ (cV i true)).symm.trans ((cross i).trans (τ (cV i false)))
  have hval : ∀ {K : Type _} [Group K] {Ψ : ∀ x y : X, Path x y → K}, IsCocycleOn univ Ψ → ∀ i,
      Ψ _ _ (e i) =
        (Ψ _ _ (τ (cV i true)))⁻¹ * (Ψ _ _ (cross i) * Ψ _ _ (τ (cV i false))) :=
    fun {K} _ {Ψ} hΨ i => by
      rw [hΨ.1 _ _ (fun _ => trivial) (fun _ => trivial),
        hΨ.1 _ _ (fun _ => trivial) (fun _ => trivial), hΨ.symm _ fun _ => trivial]
  refine ⟨_, _, e,
    ⟨fun _ _ => trivial, fun i => ⟨hπA _, hπA _⟩, fun x _ => ?_, ?_, ?_⟩⟩
  · rcases hC.cover x with hx | ⟨i, hx⟩
    · exact ⟨_, hπA _, τ ⟨x, hx⟩, fun _ => trivial⟩
    · exact ⟨_, hπA (cV i true),
        ((hjoin i x hx).symm.somePath).trans (τ (cV i true)), fun _ => trivial⟩
  · intro H _ Φ hΦ g
    obtain ⟨ΨV, hΨV, hΨA⟩ := hAV.extends' hΦ
    have hpot : ∀ i k, ∃ f : X → H, f (c i k) = 1 ∧
        ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ side i k) → ΨV _ _ p = (f x)⁻¹ * f y :=
      fun i k => by
        have := hC.simplyConnected_side i k
        exact exists_potential (hΨV.mono fun x hx => (hside i k hx).2) (c i k)
    choose f hfc hf using hpot
    let r : ι → H := fun i =>
      ΨV _ _ (τ (cV i true)) * g i * (ΨV _ _ (τ (cV i false)))⁻¹
    let F : ι → X → H := fun i x => if x ∈ side i true then f i true x else r i * f i false x
    let u : X → H := fun x => if h : ∃ i, x ∈ O i then F h.choose x else 1
    have hu : ∀ {i x}, x ∈ O i → u x = F i x := fun {i x} hx => by
      have h : ∃ i, x ∈ O i := ⟨i, hx⟩
      simp only [u, dif_pos h, huniq h.choose_spec hx]
    have hagree : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ V) → (∀ t, p t ∈ ⋃ i, O i) →
        ΨV _ _ p = (u x)⁻¹ * u y := by
      intro x y p hpV hpO
      obtain ⟨i, hi⟩ := FundamentalGroup.exists_forall_mem_of_disjoint hC.isOpen_handle hC.disjoint
        p hpO
      have hsd : ∀ t, p t ∈ side i true ∪ side i false := fun t =>
        hC.inter_eq i ▸ ⟨hi t, hpV t⟩
      rw [hu (show x ∈ O i by simpa using hi 0), hu (show y ∈ O i by simpa using hi 1)]
      rcases hsd 0 with h0 | h0
      · have hall := FundamentalGroup.forall_mem_of_disjoint_union (hC.isOpen_side i false)
          (hC.isOpen_side i true) (hC.disjoint_side i).symm p (fun t => (hsd t).symm) h0
        have hx : x ∈ side i true := by simpa using hall 0
        have hy : y ∈ side i true := by simpa using hall 1
        simp only [F, if_pos hx, if_pos hy]
        exact hf i true p hall
      · have hall := FundamentalGroup.forall_mem_of_disjoint_union (hC.isOpen_side i true)
          (hC.isOpen_side i false) (hC.disjoint_side i) p hsd h0
        have hx : x ∉ side i true := fun h =>
          Set.disjoint_left.1 (hC.disjoint_side i) h (by simpa using hall 0)
        have hy : y ∉ side i true := fun h =>
          Set.disjoint_left.1 (hC.disjoint_side i) h (by simpa using hall 1)
        simp only [F, if_neg hx, if_neg hy, hf i false p hall]
        group
    obtain ⟨Ψ, hΨ, hΨeV, hΨeO⟩ := exists_isCocycleOn_union_of_eq hC.isOpen_base
      (isOpen_iUnion hC.isOpen_handle) hΨV (isCocycleOn_increment _ u) hagree
    have hu1 : V ∪ ⋃ i, O i = univ := eq_univ_of_forall fun x =>
      (hC.cover x).imp id mem_iUnion.2
    rw [hu1] at hΨ
    refine ⟨Ψ, hΨ, fun p hp => (hΨeV p fun t => hAV.subset (hp t)).trans (hΨA p hp), fun i => ?_⟩
    have ht : u (c i true) = 1 := by
      rw [hu (hside i true (hc i true)).1]
      simp only [F, if_pos (hc i true), hfc]
    have hf' : u (c i false) = r i := by
      rw [hu (hside i false (hc i false)).1]
      simp only [F, if_neg (fun h => Set.disjoint_left.1 (hC.disjoint_side i) h (hc i false)),
        hfc, mul_one]
    rw [hval hΨ, hΨeV _ (hτV _), hΨeV _ (hτV _),
      hΨeO _ fun t => mem_iUnion.2 ⟨i, hcross i t⟩, ht, hf']
    simp only [r]
    group
  · intro H _ Ψ Ψ' hΨ hΨ' hA he x y p _ hx hy
    let d : ∀ z : V, H := fun z => Ψ _ _ (τ z) * (Ψ' _ _ (τ z))⁻¹
    have hd : ∀ {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ V),
        Ψ _ _ p = d ⟨x, by simpa using hp 0⟩ * Ψ' _ _ p * (d ⟨y, by simpa using hp 1⟩)⁻¹ := by
      intro x y p hp
      have hx : x ∈ V := by simpa using hp 0
      have hy : y ∈ V := by simpa using hp 1
      have key := hAV.toIsGroupoidOnto.eq_of_eqOn (hΨ.mono (subset_univ V))
        (hΨ'.mono (subset_univ V)) (fun q hq => hA q hq) (hπA ⟨x, hx⟩) (hπA ⟨y, hy⟩) _
        (Path.trans_mem (Path.symm_mem (hτV ⟨x, hx⟩)) (Path.trans_mem hp (hτV ⟨y, hy⟩)))
      rw [hΨ.1 _ _ (fun _ => trivial) (fun _ => trivial),
        hΨ.1 _ _ (fun _ => trivial) (fun _ => trivial), hΨ.symm _ (fun _ => trivial),
        hΨ'.1 _ _ (fun _ => trivial) (fun _ => trivial),
        hΨ'.1 _ _ (fun _ => trivial) (fun _ => trivial), hΨ'.symm _ (fun _ => trivial),
        inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq] at key
      simp only [d]
      rw [key]
      group
    let u : X → H := fun z => if hz : z ∈ V then (d ⟨z, hz⟩)⁻¹ else
      if h : ∃ i, z ∈ O i then
        (Ψ' _ _ (hjoin h.choose z h.choose_spec).somePath)⁻¹ *
          (d (cV h.choose true))⁻¹ * Ψ _ _ (hjoin h.choose z h.choose_spec).somePath
      else 1
    have huV : ∀ {z} (hz : z ∈ V), u z = (d ⟨z, hz⟩)⁻¹ := fun hz => dif_pos hz
    have hcr : ∀ i, Ψ _ _ (cross i) = d (cV i true) * Ψ' _ _ (cross i) * (d (cV i false))⁻¹ :=
      fun i => by
        have h := he i
        rw [hval hΨ, hval hΨ', inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq] at h
        rw [h]
        simp only [d]
        group
    have huO : ∀ {i z} (hz : z ∈ O i) (q : Path (c i true) z), (∀ t, q t ∈ O i) →
        u z = (Ψ' _ _ q)⁻¹ * (d (cV i true))⁻¹ * Ψ _ _ q := by
      intro i z hz q hq
      have := hC.simplyConnected_handle i
      have hqe : ∀ {Θ : ∀ x y : X, Path x y → H}, IsCocycleOn univ Θ → ∀ q' : Path (c i true) z,
          (∀ t, q' t ∈ O i) → Θ _ _ q = Θ _ _ q' := fun hΘ q' hq' =>
        cocycle_eq_of_simplyConnected hΘ (subset_univ _) hq hq'
      by_cases hzV : z ∈ V
      · rw [huV hzV]
        have hs : z ∈ side i true ∪ side i false := hC.inter_eq i ▸ ⟨hz, hzV⟩
        rcases hs with hs | hs
        · have hj := (hpc (hC.simplyConnected_side i true)).joinedIn _ (hc i true) z hs
          have hmem : ∀ t, hj.somePath t ∈ O i ∩ V := fun t => hside i true (hj.somePath_mem t)
          rw [hqe hΨ _ (fun t => (hmem t).1), hqe hΨ' _ (fun t => (hmem t).1),
            hd _ fun t => (hmem t).2]
          simp only [cV]
          group
        · have hj := (hpc (hC.simplyConnected_side i false)).joinedIn _ (hc i false) z hs
          have hmem : ∀ t, hj.somePath t ∈ O i ∩ V := fun t => hside i false (hj.somePath_mem t)
          have hmem' := Path.trans_mem (hcross i) fun t => (hmem t).1
          rw [hqe hΨ _ hmem', hqe hΨ' _ hmem', hΨ.1 _ _ (fun _ => trivial) (fun _ => trivial),
            hΨ'.1 _ _ (fun _ => trivial) (fun _ => trivial), hcr, hd _ fun t => (hmem t).2]
          simp only [cV]
          group
      · have h : ∃ i, z ∈ O i := ⟨i, hz⟩
        simp only [u, dif_neg hzV, dif_pos h]
        obtain rfl := huniq h.choose_spec hz
        rw [hqe hΨ _ (hjoin _ z h.choose_spec).somePath_mem,
          hqe hΨ' _ (hjoin _ z h.choose_spec).somePath_mem]
    have hfin : ∀ {x y : X} (p : Path x y), Ψ _ _ p = (u x)⁻¹ * Ψ' _ _ p * u y := fun {x y} p =>
      IsCocycleOn.eq_of_forall_mem (U := univ) (W := fun j : Option ι => j.elim V O)
        (fun j => by cases j <;> simp [hC.isOpen_base, hC.isOpen_handle])
        hΨ (hΨ'.gauge u)
        (fun z _ => (hC.cover z).elim (fun h => mem_iUnion.2 ⟨none, h⟩)
          fun ⟨i, h⟩ => mem_iUnion.2 ⟨some i, h⟩)
        (fun j a b r _ hr => by
          cases j with
          | none =>
            rw [huV (show a ∈ V by simpa using hr 0), huV (show b ∈ V by simpa using hr 1),
              inv_inv]
            exact hd r hr
          | some i =>
            change ∀ t, r t ∈ O i at hr
            have ha : a ∈ O i := by simpa using hr 0
            have hb : b ∈ O i := by simpa using hr 1
            have hqa := (hjoin i a ha).somePath_mem
            rw [huO ha _ hqa, huO hb _ (Path.trans_mem hqa hr),
              hΨ.1 _ _ (fun _ => trivial) (fun _ => trivial),
              hΨ'.1 _ _ (fun _ => trivial) (fun _ => trivial)]
            group)
        p fun _ => trivial
    have hone : ∀ {z} (hz : z ∈ A), u z = 1 := fun {z} hz => by
      rw [huV (hAV.subset hz)]
      simp only [d]
      rw [hAV.toIsGroupoidOnto.eq_of_eqOn (hΨ.mono (subset_univ V)) (hΨ'.mono (subset_univ V))
        (fun q hq => hA q hq) hz (hπA _) _ (hτV _), mul_inv_cancel, inv_one]
    rw [hfin p, hone hx, hone hy, inv_one, one_mul, mul_one]

end FarFloer.FibredDetection

end
