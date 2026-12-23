import Canon.Bridge.Proofs.JSJ.LimitSet
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FiniteCovolumeGroup

/-!
# Groups of finite covolume acting on trees

A group of Poincaré extensions of finite covolume has no non-trivial commutative normal subgroup.
If it acts on a tree so that the elements fixing both ends of an edge commute, exactly one of the
two sides of each edge has countably many limits in the boundary plane; the edges so oriented
lead to a fixed vertex, or to a subgroup containing all commutators in which any two elements fix
an edge. So the group fixes exactly one vertex.

## Main results

* `Manifold3.JSJBridge.eq_bot_of_commute`
* `Manifold3.JSJBridge.existsUnique_fixed_vertex`
-/

noncomputable section

open Set MeasureTheory
open scoped MatrixGroups

namespace Manifold3.JSJBridge

open Canon Canon.UpperHalfSpace3 Canon.TreeSplitting

universe u v

section Tree

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}

/-- Every vertex is on one of the two sides of an edge. -/
theorem mem_half_or (hT : T.IsTree) {a b : V} (x : V) : x ∈ half T a b ∨ x ∈ half T b a := by
  obtain ⟨p⟩ := hT.1.preconnected x a
  induction p with
  | nil => exact Or.inl (self_mem_half _ _)
  | @cons x y a h p ih =>
    by_cases he : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl (self_mem_half _ _)
      · exact Or.inr (self_mem_half _ _)
    · refine ih.imp (fun hy => half_step hy h.symm ?_) (fun hy => half_step hy h.symm ?_)
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap, Sym2.eq_swap (a := b)]

/-- The side of a neighbour is inside the side of the vertex towards another neighbour. -/
theorem half_subset (hT : T.IsTree) {x v y : V} (hxv : T.Adj x v) (hvy : T.Adj v y) (hxy : x ≠ y) :
    half T x v ⊆ half T v y := by
  intro z hz
  have hxm : x ∈ half T v y := half_step (self_mem_half _ _) hxv.symm fun he =>
    (Sym2.eq_iff.1 he).elim (fun h => hxy h.2) (fun h => hvy.ne h.1)
  have hyv : y ∈ half T v x := half_step (self_mem_half _ _) hvy fun he =>
    (Sym2.eq_iff.1 he).elim (fun h => hxy h.2.symm) (fun h => hxv.ne h.1.symm)
  have hz' : Relation.ReflTransGen (T.deleteEdges {s(x, v)}).Adj x z :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).1 hz
  clear hz
  induction hz' with
  | refl => exact hxm
  | @tail a b ha hab ih =>
    have ha' : a ∈ half T x v := (SimpleGraph.reachable_iff_reflTransGen _ _).2 ha
    refine half_step ih hab.1 fun he => ?_
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact right_notMem_half hT hxv ha'
    · exact notMem_half_symm hT hxv ha' hyv

/-- A moved walk from one side of an edge to the other crosses the edge forwards. -/
theorem exists_dart (hT : T.IsTree) (hadj : PreservesAdj G T) {a b : V} (hab : T.Adj a b) (g : G)
    {x y : V} (p : T.Walk x y) (hx : g • x ∈ half T a b) (hy : g • y ∈ half T b a) :
    ∃ d ∈ p.darts, g • d.fst = a ∧ g • d.snd = b := by
  induction p with
  | nil => exact absurd hy (notMem_half_symm hT hab hx)
  | @cons x z y h p ih =>
    rw [SimpleGraph.Walk.darts_cons]
    by_cases hz : g • z ∈ half T a b
    · exact (ih hz hy).imp fun d hd => ⟨List.mem_cons_of_mem _ hd.1, hd.2⟩
    · refine ⟨⟨(x, z), h⟩, List.mem_cons_self, ?_⟩
      rcases Sym2.eq_iff.1 (not_not.1 fun he => hz (half_step hx (hadj g h) he)) with h1 | h1
      · exact h1
      · exact absurd (h1.1 ▸ hx) (right_notMem_half hT hab)

/-- Oriented edges, at most one leaving each vertex: there is a fixed vertex, or a subgroup that
contains all commutators in which any two elements fix a common edge. -/
theorem exists_fixed_or_subgroup (hT : T.IsTree) (hadj : PreservesAdj G T) (S : V → V → Prop)
    (hone : ∀ a b, T.Adj a b → S a b ∨ S b a)
    (hout : ∀ w a b, T.Adj w a → T.Adj w b → S w a → S w b → a = b)
    (hsmul : ∀ (g : G) a b, T.Adj a b → S a b → S (g • a) (g • b)) :
    (∃ w : V, ∀ g : G, g • w = w) ∨ ∃ K : Subgroup G, (∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ K) ∧
      ∀ k ∈ K, ∀ l ∈ K, ∃ a b : V, T.Adj a b ∧ (k • a = a ∧ k • b = b) ∧ l • a = a ∧ l • b = b := by
  by_cases hsink : ∃ w, ∀ a, T.Adj w a → ¬ S w a
  · obtain ⟨w, hw⟩ := hsink
    refine Or.inl ⟨w, fun g => ?_⟩
    by_contra hne
    have hgw : ∀ a, T.Adj (g • w) a → ¬ S (g • w) a := fun a ha hS => hw (g⁻¹ • a)
      (by simpa using hadj g⁻¹ ha) (by simpa using hsmul g⁻¹ _ _ ha hS)
    have key : ∀ {b c : V} (p : T.Walk b c), p.IsPath → ∀ a, T.Adj b a → S b a → a ∉ p.support →
        ∃ d, T.Adj c d ∧ S c d := by
      intro b c p
      induction p with
      | nil => exact fun _ a ha hS _ => ⟨a, ha, hS⟩
      | @cons b d c h p ih =>
        intro hp a ha hS hsupp
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hsupp
        have hda : d ≠ a := fun he => hsupp.2 (he ▸ p.start_mem_support)
        exact ih hp.1 b h.symm ((hone b d h).resolve_left fun h' => hda (hout b d a h ha h' hS))
          hp.2
    obtain ⟨p, hp⟩ := hT.1.exists_isPath w (g • w)
    revert hgw hne p
    generalize g • w = w'
    intro hne hgw p hp
    cases p with
    | nil => exact hne rfl
    | @cons _ d _ h p =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      obtain ⟨a, ha, hS⟩ := key p hp.1 w h.symm ((hone w d h).resolve_left (hw d h)) hp.2
      exact hgw a ha hS
  push Not at hsink
  choose o ho hoS using hsink
  have heq : ∀ (g : G) w, o (g • w) = g • o w := fun g w =>
    hout _ _ _ (ho _) (hadj g (ho w)) (hoS _) (hsmul g _ _ (ho w) (hoS w))
  have hcomm : ∀ (g : G) (n : ℕ) w, o^[n] (g • w) = g • o^[n] w := by
    intro g n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro w; rw [Function.iterate_succ_apply, heq, ih, Function.iterate_succ_apply]
  -- any two vertices have a common descendant
  have hconf : ∀ a b, ∃ i j, o^[i] a = o^[j] b := by
    intro a b
    obtain ⟨p⟩ := hT.1.preconnected a b
    induction p with
    | nil => exact ⟨0, 0, rfl⟩
    | @cons a c b h p ih =>
      obtain ⟨i, j, hij⟩ := ih
      rcases hone a c h with hS | hS
      · exact ⟨i + 1, j, by
          rw [Function.iterate_succ_apply, hout a (o a) c (ho a) h (hoS a) hS, hij]⟩
      · exact ⟨i, j + 1, by
          rw [Function.iterate_succ_apply', ← hij, ← Function.iterate_succ_apply' o i c,
            Function.iterate_succ_apply, hout c (o c) a (ho c) h.symm (hoS c) hS]⟩
  obtain ⟨w⟩ := hT.1.nonempty
  have mono : ∀ {a b : V} {n : ℕ} (m : ℕ), o^[n] a = o^[n] b → o^[m + n] a = o^[m + n] b :=
    fun {a b n} m h => by rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply]
  let K : Subgroup G :=
    { carrier := {g | ∃ n, o^[n] (g • w) = o^[n] w}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {g h} ⟨n, hn⟩ ⟨m, hm⟩ => ⟨m + n, by
        rw [mul_smul, hcomm, add_comm, Function.iterate_add_apply, hm,
          ← Function.iterate_add_apply, add_comm, ← hcomm, mono m hn]⟩
      inv_mem' := fun {g} ⟨n, hn⟩ => ⟨n, by rw [hcomm, inv_smul_eq_iff, ← hcomm, hn]⟩ }
  refine Or.inr ⟨K, fun g h => ?_, fun k hk l hl => ?_⟩
  · obtain ⟨i, j, hij⟩ := hconf (g • w) w
    obtain ⟨i', j', hij'⟩ := hconf (h • w) w
    refine ⟨i + i', ?_⟩
    have e1 : o^[i + i'] ((g * h) • w) = o^[j + j'] w := by
      rw [mul_smul, hcomm, Function.iterate_add_apply, hij', ← Function.iterate_add_apply,
        add_comm i j', Function.iterate_add_apply, ← hcomm, ← hcomm, hij,
        ← Function.iterate_add_apply, add_comm]
    have e2 : o^[i + i'] ((h * g) • w) = o^[j + j'] w := by
      rw [add_comm i, mul_smul, hcomm, Function.iterate_add_apply, hij,
        ← Function.iterate_add_apply, add_comm i' j, Function.iterate_add_apply, ← hcomm, ← hcomm,
        hij', ← Function.iterate_add_apply]
    rw [show g⁻¹ * h⁻¹ * g * h = (h * g)⁻¹ * (g * h) by group, mul_smul, hcomm, e1, ← e2, hcomm,
      inv_smul_smul]
  · obtain ⟨n, hn⟩ := hk
    obtain ⟨m, hm⟩ := hl
    have hn' := mono m hn
    have hm' := mono n hm
    rw [hcomm] at hn' hm'
    rw [add_comm n] at hm'
    exact ⟨_, _, ho (o^[m + n] w), ⟨hn', by rw [← heq, hn']⟩, hm', by rw [← heq, hm']⟩

end Tree

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]
  (hΓ : IsUniformizingGroup Γ X) (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)

include hΓ hlift in
/-- A non-trivial element fixes one or two ideal points. -/
theorem exists_fixed_pair {γ : Γ} (hγ : γ ≠ 1) :
    ∃ l₁ l₂ : IdealSphere, ∀ θ : IdealSphere, γ.1 • θ = θ ↔ θ = l₁ ∨ θ = l₂ := by
  obtain ⟨g, hg⟩ := hΓ.exists_centraliserFrame hlift hγ
  have reduce : ∀ (D : SL(2, ℂ)) (θ : IdealSphere),
      toIsometryEquiv (g * D * g⁻¹) • θ = θ ↔
        toIsometryEquiv D • (toIsometryEquiv g)⁻¹ • θ = (toIsometryEquiv g)⁻¹ • θ := fun D θ => by
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]
  rcases hg with ⟨α, hα, hγg, -⟩ | ⟨hγg, -⟩
  · refine ⟨toIsometryEquiv g • IdealSphere.top, toIsometryEquiv g • idealOrigin, fun θ => ?_⟩
    rw [hγg, reduce, ← inv_smul_eq_iff (b := IdealSphere.top),
      ← inv_smul_eq_iff (b := idealOrigin)]
    generalize (toIsometryEquiv g)⁻¹ • θ = η
    obtain ⟨htop, horig⟩ := formAction_dilationMatrix α
    have hr : 0 < Complex.normSq α := Complex.normSq_pos.2 α.ne_zero
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨c, hc, hcη⟩ := IdealSphere.exists_formAction_eq_smul h
      by_contra! hne
      have h1 := formInner_formAction (toIsometryEquiv (dilationMatrix α)) η.1 IdealSphere.top.1
      have h2 := formInner_formAction (toIsometryEquiv (dilationMatrix α)) η.1 idealOrigin.1
      rw [hcη, htop, formInner_smul_smul, mul_eq_right₀ (IdealSphere.formInner_pos_of_ne hne.1).ne']
        at h1
      rw [hcη, horig, formInner_smul_smul, mul_eq_right₀ (IdealSphere.formInner_pos_of_ne hne.2).ne']
        at h2
      refine hα ?_
      have h3 : Complex.normSq α ^ 2 = 1 := by
        field_simp at h2
        rw [sq]
        nlinarith
      exact (pow_eq_one_iff_of_nonneg hr.le two_ne_zero).1 h3
    · rintro (rfl | rfl)
      · exact IdealSphere.smul_eq_of_formAction_eq hr.ne' htop
      · exact IdealSphere.smul_eq_of_formAction_eq (inv_ne_zero hr.ne') horig
  · refine ⟨toIsometryEquiv g • IdealSphere.top, toIsometryEquiv g • IdealSphere.top, fun θ => ?_⟩
    rw [hγg, frameTranslation, reduce, or_self, ← inv_smul_eq_iff (b := IdealSphere.top)]
    generalize (toIsometryEquiv g)⁻¹ • θ = η
    refine ⟨fun h => ?_, fun h => h ▸ toIsometryEquiv_smul_top (by simp [translationMatrix_coe])⟩
    obtain ⟨c, -, hc⟩ := IdealSphere.exists_formAction_eq_smul h
    rw [formAction_toIsometryEquiv, congrMatrix_mulVec] at hc
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp [translationMatrix_coe, formCoords, coordForm, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] at h1 h2
    have hn : η.1 2 ^ 2 + η.1 3 ^ 2 = η.1 0 * η.1 1 := by
      have h' := η.2.1
      simp only [formInner] at h'
      linarith
    have ht : η.1 0 + η.1 1 = 2 := η.2.2
    have h10 : η.1 1 = 0 := by
      by_contra hne
      have hc1 : c = 1 := (mul_eq_right₀ hne).1 h1.symm
      rw [hc1, one_mul] at h2
      exact hne (by linarith)
    rw [h10, mul_zero] at hn
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp [IdealSphere.top, h10] <;> nlinarith

section FiniteCovolume

variable {s : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
  (hsf : hyperbolicMeasure s ≠ ⊤)
include hΓ hlift hs hsf

/-- A group of finite covolume has no non-trivial commutative normal subgroup. -/
theorem eq_bot_of_commute (K : Subgroup Γ) (hnorm : ∀ k ∈ K, ∀ δ : Γ, δ * k * δ⁻¹ ∈ K)
    (hcomm : ∀ a ∈ K, ∀ b ∈ K, Commute a b) : K = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall K).2 fun k hk => by_contra fun hne => ?_
  obtain ⟨l, l', hl⟩ := exists_fixed_pair hΓ hlift hne
  have hne2 : k * k ≠ 1 := fun h =>
    hne (hΓ.eq_one_of_pow_eq_one_of_lift hlift k 2 two_pos (by rw [pow_two, h]))
  obtain ⟨m₁, m₂, hm⟩ := exists_fixed_pair hΓ hlift hne2
  let S : Set IdealSphere := range fun δ : Γ => δ.1 • l
  have hsub : S ⊆ {m₁, m₂} := by
    rintro _ ⟨δ, rfl⟩
    have hkl : k.1 • l = l := (hl l).2 (Or.inl rfl)
    have hne' : δ * k * δ⁻¹ ≠ 1 := fun h => hne (conj_eq_one_iff.1 h)
    obtain ⟨x, y, hxy⟩ := exists_fixed_pair hΓ hlift hne'
    have hw : (δ * k * δ⁻¹).1 • (δ.1 • l) = δ.1 • l := by
      show (δ.1 * k.1 * δ.1⁻¹) • δ.1 • l = δ.1 • l
      rw [mul_smul, mul_smul, inv_smul_smul, hkl]
    have hperm : ∀ θ : IdealSphere, (δ * k * δ⁻¹).1 • θ = θ →
        (δ * k * δ⁻¹).1 • k.1 • θ = k.1 • θ := fun θ hθ => by
      rw [← mul_smul, show (δ * k * δ⁻¹).1 * k.1 = k.1 * (δ * k * δ⁻¹).1 from
        congrArg Subtype.val (hcomm _ (hnorm k hk δ) _ hk).eq, mul_smul, hθ]
    refine (hm _).1 ?_
    show (k.1 * k.1) • δ.1 • l = δ.1 • l
    rw [mul_smul]
    set w := δ.1 • l
    have h0 := (hxy w).1 hw
    have h1 := (hxy _).1 (hperm w hw)
    have h2 := (hxy _).1 (hperm _ (hperm w hw))
    have hinj := MulAction.injective (β := IdealSphere) k.1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      first
        | exact h2.trans h0.symm
        | exact (congrArg (k.1 • ·) (h1.trans h0.symm)).trans (h1.trans h0.symm)
        | exact (h2.trans h1.symm).trans (hinj (h2.trans h1.symm))
  obtain ⟨δ, η, ⟨ε, rfl⟩, hη⟩ := hΓ.no_finite_orbit_of_measure_ne_top hlift hs hsf S
    (((finite_singleton m₂).insert m₁).subset hsub) (range_nonempty _)
  exact hη ⟨δ * ε, mul_smul _ _ _⟩

/-- A group of finite covolume is not commutative. -/
theorem exists_not_commute : ∃ a b : Γ, ¬ Commute a b := by
  by_contra! h
  have h1 : ∀ γ : Γ, γ = 1 := fun γ => (Subgroup.eq_bot_iff_forall _).1
    (eq_bot_of_commute hΓ hlift hs hsf ⊤ (fun _ _ _ => trivial) fun a _ b _ => h a b) γ trivial
  obtain ⟨δ, η, hη, hδ⟩ := hΓ.no_finite_orbit_of_measure_ne_top hlift hs hsf
    {IdealSphere.top} (finite_singleton _) (singleton_nonempty _)
  refine hδ ?_
  rw [h1 δ, OneMemClass.coe_one, one_smul]
  exact hη

/-- A group of finite covolume that acts on a tree with commuting edge stabilisers fixes exactly
one vertex. -/
theorem existsUnique_fixed_vertex {V : Type*} [MulAction Γ V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : PreservesAdj Γ T)
    (hedge : ∀ a b, T.Adj a b → ∀ γ δ : Γ, γ • a = a → γ • b = b → δ • a = a → δ • b = b →
      Commute γ δ) :
    ∃! w : V, ∀ γ : Γ, γ • w = w := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_not_commute hΓ hlift hs hsf
  obtain ⟨ι, _, ⟨C⟩⟩ := hΓ.exists_cuspCover_of_measure_ne_top hlift hs hsf
  obtain ⟨v₀⟩ := hT.1.nonempty
  let side : V → V → Set Γ := fun a b => {γ | γ • v₀ ∈ half T a b}
  let S : V → V → Prop := fun a b => (limitSet (side a b)).Countable
  have huniv : ∀ {A B : Set Γ}, A ∪ B = univ → limitSet A ∪ limitSet B = univ := fun h => by
    rw [← limitSet_union, h, limitSet_univ hlift hΓ C]
  have hside : ∀ a b, side a b ∪ side b a = univ := fun a b =>
    eq_univ_of_forall fun γ => mem_half_or hT _
  have hone : ∀ a b, T.Adj a b → S a b ∨ S b a := fun a b hab => by
    refine countable_or_countable (huniv (hside a b)) ?_
    let E : Set Γ := {γ | γ • a = a ∧ γ • b = b}
    refine ((countable_cuspPoints hlift hΓ C).union (finite_limitSet_of_commute hlift
      (G := E) fun γ hγ δ hδ => hedge a b hab γ δ hγ.1 hγ.2 hδ.1 hδ.2).countable).mono ?_
    rintro z ⟨hzA, hzB⟩
    by_cases hz : z ∈ cuspPoints hlift C
    · exact Or.inl hz
    refine Or.inr (mem_limitSet_of_crossing hlift hΓ C (hside a b) hz hzA hzB fun f => ?_)
    classical
    obtain ⟨p⟩ := hT.1.preconnected v₀ (f • v₀)
    let κ : T.Dart → Γ := fun d =>
      if h : ∃ k : Γ, k • d.fst = a ∧ k • d.snd = b then h.choose else 1
    refine ⟨κ '' {d | d ∈ p.darts}, (List.finite_toSet _).image κ, fun γ hγ hγf => ?_⟩
    obtain ⟨d, hd, h1, h2⟩ := exists_dart hT hadj hab γ p hγ
      (by rw [← mul_smul]; exact hγf)
    have hex : ∃ k : Γ, k • d.fst = a ∧ k • d.snd = b := ⟨γ, h1, h2⟩
    refine ⟨κ d, ⟨d, hd, rfl⟩, ?_⟩
    simp only [κ, dif_pos hex]
    obtain ⟨hk1, hk2⟩ := hex.choose_spec
    constructor
    · rw [mul_smul, inv_smul_eq_iff.2 hk1.symm, h1]
    · rw [mul_smul, inv_smul_eq_iff.2 hk2.symm, h2]
  have hout : ∀ w a b, T.Adj w a → T.Adj w b → S w a → S w b → a = b := by
    intro w a b ha hb hSa hSb
    by_contra hne
    have hcover : side w a ∪ side w b = univ := eq_univ_of_forall fun γ =>
      (mem_half_or hT (γ • v₀)).imp id fun h => half_subset hT ha.symm hb hne h
    have hcount := hSa.union hSb
    rw [huniv hcover] at hcount
    simpa using (hcount.dense_compl ℝ).nonempty
  have hsmul : ∀ (g : Γ) a b, T.Adj a b → S a b → S (g • a) (g • b) := fun g a b _ hS =>
    (countable_limitSet_mul_left hlift g (A := side a b) hS).mono <|
      limitSet_mono (A := side (g • a) (g • b)) (B := (g * ·) '' side a b) fun γ hγ =>
        ⟨g⁻¹ * γ, by
          show (g⁻¹ * γ) • v₀ ∈ half T a b
          rw [mul_smul]
          simpa using smul_mem_half hadj g⁻¹ hγ, mul_inv_cancel_left g γ⟩
  have hfix : ∃ w : V, ∀ γ : Γ, γ • w = w := by
    refine (exists_fixed_or_subgroup hT hadj S hone hout hsmul).resolve_right ?_
    rintro ⟨K, hK, hKe⟩
    have hbot : K = ⊥ := eq_bot_of_commute hΓ hlift hs hsf K
      (fun k hk δ => by
        have h := K.mul_mem (hK δ⁻¹ k⁻¹) hk
        rwa [show δ⁻¹⁻¹ * k⁻¹⁻¹ * δ⁻¹ * k⁻¹ * k = δ * k * δ⁻¹ by group] at h)
      fun k hk l hl => by
        obtain ⟨a, b, hab, ⟨h1, h2⟩, h3, h4⟩ := hKe k hk l hl
        exact hedge a b hab k l h1 h2 h3 h4
    have h1 := (Subgroup.eq_bot_iff_forall K).1 hbot _ (hK x₀ y₀)
    refine hxy₀ ?_
    calc x₀ * y₀ = y₀ * x₀ * (x₀⁻¹ * y₀⁻¹ * x₀ * y₀) := by group
      _ = y₀ * x₀ := by rw [h1, mul_one]
  obtain ⟨w, hw⟩ := hfix
  refine ⟨w, hw, fun w' hw' => by_contra fun hne => ?_⟩
  obtain ⟨p, hp⟩ := hT.1.exists_isPath w w'
  cases p with
  | nil => exact hne rfl
  | @cons _ x _ h p =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hwx : w' ∈ half T x w := walk_mem_half p hp.2 (self_mem_half _ _)
    have hx : ∀ γ : Γ, γ • x = x := fun γ => by
      by_contra hne'
      have h1 : T.Adj (γ • x) w := by simpa [hw γ] using hadj γ h.symm
      have h2 : w' ∈ half T (γ • x) w := by
        simpa [hw γ, hw' γ] using smul_mem_half hadj γ hwx
      exact notMem_half_symm hT h.symm hwx (half_subset hT h1 h hne' h2)
    exact hxy₀ (hedge w x h x₀ y₀ (hw x₀) (hx x₀) (hw y₀) (hx y₀))

end FiniteCovolume

end Manifold3.JSJBridge

end
