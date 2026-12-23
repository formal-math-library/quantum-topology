import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing

/-!
# Tuples of families of bordisms over a space of parameters

Families of bordisms over a topological simplex and smooth families over an extended simplex are
both tuples of disjoint fibrewise submanifolds of `ℝ^∞ × ℝ^d` over a space of parameters, cut by
intervals which vary continuously. These tuples pull back along continuous maps of parameters and
glue along finite closed covers.

## Main definitions

* `HigherBord.ParamFamily n d m k P`: the tuples over the space `P`.
* `HigherBord.ParamFamily.pull`: the pullback along a continuous map.
* `HigherBord.ParamFamily.SameMember`: two tuples have the same member over two parameters.

## Main results

* `HigherBord.ParamFamily.exists_glue`: gluing along a finite closed cover.
-/

open Set

namespace HigherBord

variable {n d m : ℕ} {k : Fin d → ℕ} {P P' P'' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P'']

/-- A grid of intervals over a space of parameters: in each direction ordered closed intervals
with continuous end points. -/
@[ext]
structure ParamGrid (k : Fin d → ℕ) (P : Type) [TopologicalSpace P] where
  /-- The left end points. -/
  lo : ∀ i, Fin (k i + 1) → C(P, ℝ)
  /-- The right end points. -/
  hi : ∀ i, Fin (k i + 1) → C(P, ℝ)
  lo_lt_hi : ∀ i j s, lo i j s < hi i j s
  monotone_lo : ∀ i s, Monotone fun j ↦ lo i j s
  monotone_hi : ∀ i s, Monotone fun j ↦ hi i j s

/-- The open box spanned by a grid, over the space of parameters. -/
def ParamGrid.box (I : ParamGrid k P) : Set ((Fin d → ℝ) × P) :=
  {q | ∀ i, q.1 i ∈ Ioo (I.lo i 0 q.2) (I.hi i (Fin.last (k i)) q.2)}

/-- The pullback of a grid along a map of parameters. -/
def ParamGrid.pull (I : ParamGrid k P) (g : C(P', P)) : ParamGrid k P' where
  lo i j := (I.lo i j).comp g
  hi i j := (I.hi i j).comp g
  lo_lt_hi i j _ := I.lo_lt_hi i j _
  monotone_lo i _ := I.monotone_lo i _
  monotone_hi i _ := I.monotone_hi i _

/-- The time and the parameter of a point over a space of parameters. -/
def paramTime (p : Canon.Bordism.Ambient d × P) : (Fin d → ℝ) × P := (p.1.2, p.2)

theorem continuous_paramTime : Continuous (paramTime (d := d) (P := P)) :=
  (continuous_snd.comp continuous_fst).prodMk continuous_snd

/-- The inclusion of `ℝ^N × ℝ^d`, with parameters, by extending with zero. -/
def paramIncl (N : ℕ) (q : ((Fin N → ℝ) × (Fin d → ℝ)) × P) : Canon.Bordism.Ambient d × P :=
  ((fun j ↦ if h : j < N then q.1.1 ⟨j, h⟩ else 0, q.1.2), q.2)

theorem continuous_paramIncl (N : ℕ) : Continuous (paramIncl (d := d) (P := P) N) := by
  refine ((continuous_pi fun j ↦ ?_).prodMk (by fun_prop)).prodMk continuous_snd
  by_cases h : j < N
  · simp only [dif_pos h]; fun_prop
  · simp only [dif_neg h]; fun_prop

omit [TopologicalSpace P] in
theorem exists_paramIncl {N : ℕ} {p : Canon.Bordism.Ambient d × P}
    (h : ∀ j, N ≤ j → p.1.1 j = 0) : ∃ q, paramIncl N q = p := by
  refine ⟨((fun j ↦ p.1.1 j, p.1.2), p.2), ?_⟩
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
  by_cases hj : j < N
  · simp [paramIncl, hj]
  · simp [paramIncl, hj, h j (not_lt.1 hj)]

/-- The vertical tangent space of a family over a space of parameters. -/
noncomputable def paramTangent (M : Set (Canon.Bordism.Ambient d × P))
    (p : Canon.Bordism.Ambient d × P) : Submodule ℝ (Canon.Bordism.Ambient d) :=
  Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ M} p.1)

/-- A family of `n`-dimensional bordisms in `ℝ^N` over a space of parameters, cut by a grid. -/
structure IsParamFamilyIn (n N : ℕ) (I : ParamGrid k P)
    (M : Set (Canon.Bordism.Ambient d × P)) : Prop where
  mem_box : ∀ p ∈ M, paramTime p ∈ I.box
  eq_zero : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0
  isFibrewiseSubmanifold : Canon.Bordism.IsFibrewiseSubmanifold n (paramIncl N ⁻¹' M)
  isClosed : ∀ p ∈ closure M, paramTime p ∈ I.box → p ∈ M
  bounded : Bornology.IsBounded ((fun p ↦ p.1.1) '' M)
  submersive : ∀ p ∈ M, ∀ i, ∀ j, p.1.2 i ∈ Icc (I.lo i j p.2) (I.hi i j p.2) →
    Canon.Bordism.SurjectsOntoTimesFrom (paramTangent M p) i

namespace IsParamFamilyIn

variable {I : ParamGrid k P} {M : Set (Canon.Bordism.Ambient d × P)} {N N' : ℕ}

/-- A family in `ℝ^N` is one in every larger space. -/
theorem mono (hM : IsParamFamilyIn n N I M) (hle : N ≤ N') : IsParamFamilyIn n N' I M := by
  refine { hM with eq_zero := fun p hp j hj ↦ hM.eq_zero p hp j (hle.trans hj),
                   isFibrewiseSubmanifold := ?_ }
  let ι : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N' → ℝ) × (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (fun j ↦ if h : (j : ℕ) < N then v.1 ⟨j, h⟩ else 0, v.2)
        map_add' := fun v w ↦ by ext j <;> simp; split <;> simp
        map_smul' := fun c v ↦ by ext j <;> simp }
  let r : (Fin N' → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (fun j ↦ v.1 (Fin.castLE hle j), v.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hιr : ∀ e, r (ι e) = e := fun e ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [ι, r]
  have hincl : ∀ q, paramIncl (P := P) N' (Prod.map ι id q) = paramIncl N q := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N
    · simp [paramIncl, ι, hj, hj.trans_le hle]
    · simp [paramIncl, ι, hj]
  convert hM.isFibrewiseSubmanifold.image_of_retraction ι r hιr using 1
  ext q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := exists_paramIncl (hM.eq_zero _ hq)
    refine ⟨q₀, show paramIncl N q₀ ∈ M from hq₀ ▸ hq, ?_⟩
    rw [← hincl] at hq₀
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_)
      (congrArg (fun p : Canon.Bordism.Ambient d × P ↦ p.1.2) hq₀))
      (congrArg (fun p : Canon.Bordism.Ambient d × P ↦ p.2) hq₀)
    simpa [paramIncl] using congrArg (fun p : Canon.Bordism.Ambient d × P ↦ p.1.1 j) hq₀
  · rintro ⟨q₀, hq₀, rfl⟩
    show paramIncl N' _ ∈ M
    rw [hincl]
    exact hq₀

/-- The pullback of a family along a continuous map of parameters. -/
theorem pull (hM : IsParamFamilyIn n N I M) (g : C(P', P)) :
    IsParamFamilyIn n N (I.pull g) (Prod.map id g ⁻¹' M) where
  mem_box _ hp := hM.mem_box _ hp
  eq_zero _ hp := hM.eq_zero _ hp
  isFibrewiseSubmanifold := hM.isFibrewiseSubmanifold.preimage g.continuous
  isClosed _ hp hbox := hM.isClosed _
    (map_mem_closure (continuous_id.prodMap g.continuous) hp fun _ h ↦ h) hbox
  bounded := hM.bounded.subset fun _ ⟨_, hp, h⟩ ↦ ⟨_, hp, h⟩
  submersive _ hp := hM.submersive _ hp

/-- A family is proper over the box. -/
theorem proper [T2Space P] (hM : IsParamFamilyIn n N I M) {K : Set ((Fin d → ℝ) × P)}
    (hK : IsCompact K) (hKB : K ⊆ I.box) : IsCompact (M ∩ paramTime ⁻¹' K) := by
  choose C hC using fun j : ℕ ↦
    isBounded_iff_forall_norm_le.1 (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j)
  refine ((((isCompact_univ_pi fun j ↦ isCompact_closedBall (0 : ℝ) (C j))).prod
    (hK.image continuous_fst)).prod (hK.image continuous_snd)).of_isClosed_subset
      (isClosed_of_closure_subset fun p hp ↦ ?_) fun p hp ↦ ?_
  · have hpK : paramTime p ∈ K := closure_minimal (fun q hq ↦ hq.2)
      (hK.isClosed.preimage continuous_paramTime) hp
    exact ⟨hM.isClosed p (closure_mono inter_subset_left hp) (hKB hpK), hpK⟩
  · refine ⟨⟨fun j _ ↦ ?_, ⟨_, hp.2, rfl⟩⟩, ⟨_, hp.2, rfl⟩⟩
    rw [mem_closedBall_zero_iff]
    exact hC j _ ⟨p.1.1, ⟨p, hp.1, rfl⟩, rfl⟩

end IsParamFamilyIn

/-- A tuple of `m` disjoint families of `n`-dimensional bordisms over a space of parameters, with
common intervals, each in some `ℝ^N`. -/
@[ext]
structure ParamFamily (n d m : ℕ) (k : Fin d → ℕ) (P : Type) [TopologicalSpace P] where
  /-- The intervals. -/
  grid : ParamGrid k P
  /-- The members of the tuple. -/
  part : Fin m → Set (Canon.Bordism.Ambient d × P)
  isFamily : ∀ β, ∃ N, IsParamFamilyIn n N grid (part β)
  disjoint : Pairwise (Function.onFun Disjoint part)

namespace ParamFamily

/-- The union of the members of a tuple. -/
def total (F : ParamFamily n d m k P) : Set (Canon.Bordism.Ambient d × P) := ⋃ β, F.part β

/-- The pullback of a tuple along a continuous map of parameters. -/
def pull (F : ParamFamily n d m k P) (g : C(P', P)) : ParamFamily n d m k P' where
  grid := F.grid.pull g
  part β := Prod.map id g ⁻¹' F.part β
  isFamily β := (F.isFamily β).imp fun _ h ↦ h.pull g
  disjoint _ _ h := (F.disjoint h).preimage _

/-- All members of a tuple lie in one `ℝ^N`. -/
theorem exists_forall_isParamFamilyIn (F : ParamFamily n d m k P) :
    ∃ N, ∀ β, IsParamFamilyIn n N F.grid (F.part β) := by
  choose N hN using F.isFamily
  exact ⟨Finset.univ.sup N, fun β ↦ (hN β).mono (Finset.le_sup (Finset.mem_univ β))⟩

/-- Two tuples have the same member over a pair of parameters. -/
def SameMember (F : ParamFamily n d m k P) (s : P) (F' : ParamFamily n d m k P') (s' : P') :
    Prop :=
  (∀ i j, F.grid.lo i j s = F'.grid.lo i j s' ∧ F.grid.hi i j s = F'.grid.hi i j s') ∧
    ∀ e β, (e, s) ∈ F.part β ↔ (e, s') ∈ F'.part β

/-- Tuples with the same members are equal. -/
theorem eq_of_sameMember {F F' : ParamFamily n d m k P} (h : ∀ s, F.SameMember s F' s) :
    F = F' := by
  refine ParamFamily.ext (ParamGrid.ext ?_ ?_) (funext fun β ↦ Set.ext fun p ↦ (h p.2).2 p.1 β)
  · funext i j
    exact ContinuousMap.ext fun s ↦ ((h s).1 i j).1
  · funext i j
    exact ContinuousMap.ext fun s ↦ ((h s).1 i j).2

/-- Tuples with the same member have the same points over the two parameters. -/
theorem SameMember.mem_total_iff {F : ParamFamily n d m k P} {s : P}
    {F' : ParamFamily n d m k P'} {s' : P'} (h : F.SameMember s F' s')
    (e : Canon.Bordism.Ambient d) : (e, s) ∈ F.total ↔ (e, s') ∈ F'.total := by
  simp only [total, mem_iUnion, h.2 e]

variable {ι : Type*} [Finite ι] {C : ι → Set P'}

/-- Tuples given on the members of a finite closed cover, with the same members on overlaps,
glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (F : ∀ j, ParamFamily n d m k (C j))
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (F j).SameMember ⟨x, h⟩ (F j') ⟨x, h'⟩) :
    ∃ G : ParamFamily n d m k P', ∀ j (x : C j), G.SameMember x (F j) x := by
  choose sel hsel using hcov
  have hU : ⋃ j, C j = univ := iUnion_eq_univ_iff.2 fun x ↦ ⟨sel x, hsel x⟩
  have hglue : ∀ f : ∀ j, C(C j, ℝ),
      (∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'), f j ⟨x, h⟩ = f j' ⟨x, h'⟩) →
      Continuous fun x ↦ f (sel x) ⟨x, hsel x⟩ := fun f hag ↦
    (locallyFinite_of_finite C).continuous hU hC fun j ↦
      continuousOn_iff_continuous_domRestrict.2 <|
        (f j).continuous.congr fun x ↦ (hag (sel x.1) j x.1 (hsel x.1) x.2).symm
  let I : ParamGrid k P' :=
    { lo := fun i t ↦ ⟨fun x ↦ (F (sel x)).grid.lo i t ⟨x, hsel x⟩,
        hglue (fun j ↦ (F j).grid.lo i t) fun j j' x h h' ↦ ((hagree j j' x h h').1 i t).1⟩
      hi := fun i t ↦ ⟨fun x ↦ (F (sel x)).grid.hi i t ⟨x, hsel x⟩,
        hglue (fun j ↦ (F j).grid.hi i t) fun j j' x h h' ↦ ((hagree j j' x h h').1 i t).2⟩
      lo_lt_hi := fun i t x ↦ (F (sel x)).grid.lo_lt_hi i t _
      monotone_lo := fun i x ↦ (F (sel x)).grid.monotone_lo i _
      monotone_hi := fun i x ↦ (F (sel x)).grid.monotone_hi i _ }
  let M : Fin m → Set (Canon.Bordism.Ambient d × P') := fun β ↦
    {p | (p.1, ⟨p.2, hsel p.2⟩) ∈ (F (sel p.2)).part β}
  have hM : ∀ β j (x : C j) e, (e, x.1) ∈ M β ↔ (e, x) ∈ (F j).part β := fun β j x e ↦
    (hagree (sel x.1) j x.1 (hsel x.1) x.2).2 e β
  choose N hN using fun j ↦ (F j).exists_forall_isParamFamilyIn
  obtain ⟨N₀, hN₀⟩ : BddAbove (range N) := (finite_range N).bddAbove
  have hF : ∀ j β, IsParamFamilyIn n N₀ (F j).grid ((F j).part β) := fun j β ↦
    (hN j β).mono (hN₀ ⟨j, rfl⟩)
  refine ⟨⟨I, M, fun β ↦ ⟨N₀, ?_⟩, fun β γ hne ↦ disjoint_left.2 fun p hp hq ↦
      disjoint_left.1 ((F (sel p.2)).disjoint hne) hp hq⟩,
    fun j x ↦ ⟨fun i t ↦ (hagree (sel x.1) j x.1 (hsel x.1) x.2).1 i t, fun e β ↦ hM β j x e⟩⟩
  constructor
  · exact fun p hp ↦ (hF _ β).mem_box _ hp
  · exact fun p hp ↦ (hF _ β).eq_zero _ hp
  · refine Canon.Bordism.IsFibrewiseSubmanifold.of_closedCover hC (fun x ↦ ⟨sel x, hsel x⟩)
      fun j ↦ ?_
    convert (hF j β).isFibrewiseSubmanifold using 1
    ext y
    exact hM β j y.2 _
  · intro p hp hbox
    let emb : ∀ j, Canon.Bordism.Ambient d × C j → Canon.Bordism.Ambient d × P' :=
      fun j y ↦ (y.1, y.2.1)
    have hMeq : M β = ⋃ j, emb j '' (F j).part β := by
      refine Set.ext fun q ↦ ⟨fun hq ↦ mem_iUnion.2
        ⟨sel q.2, (q.1, ⟨q.2, hsel q.2⟩), hq, rfl⟩, fun hq ↦ ?_⟩
      obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hq
      exact (hM β j y.2 y.1).2 hy
    rw [hMeq, closure_iUnion_of_finite] at hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    have hce : Topology.IsClosedEmbedding (emb j) :=
      Topology.IsClosedEmbedding.id.prodMap (hC j).isClosedEmbedding_subtypeVal
    rw [hce.closure_image_eq] at hj
    obtain ⟨y, hy, rfl⟩ := hj
    refine (hM β j y.2 y.1).2 ((hF j β).isClosed y hy fun i ↦ ?_)
    have hI := hagree (sel y.2.1) j y.2.1 (hsel y.2.1) y.2.2
    show y.1.2 i ∈ Ioo ((F j).grid.lo i 0 y.2) ((F j).grid.hi i (Fin.last (k i)) y.2)
    rw [← (hI.1 i 0).1, ← (hI.1 i (Fin.last _)).2]
    exact hbox i
  · refine ((Bornology.isBounded_iUnion).2 fun j ↦ (hF j β).bounded).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨_, (p.1, ⟨p.2, hsel p.2⟩), hp, rfl⟩
  · intro p hp i t ht
    have := (hF (sel p.2) β).submersive _ hp i t ht
    have heq : {e | (e, p.2) ∈ M β} = {e | (e, (⟨p.2, hsel p.2⟩ : C (sel p.2))) ∈
        (F (sel p.2)).part β} :=
      Set.ext fun e ↦ hM β _ ⟨p.2, hsel p.2⟩ e
    simpa only [paramTangent, heq] using this

end ParamFamily

end HigherBord
