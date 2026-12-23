/-
Rows on the caps of a storey, family by family.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Good.TrimmedCaps
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCongr

/-!
# Rows on the caps, family by family

When the families of caps of a storey, thickened otherwise, carry rows with filled corners off the
body and off each other, they are caps of the same storey with rows indexed by these families, and
the double points of all are those of the numbered families.

## Main results

* `DiscEmbedding.IsStorey.exists_familyPlans`: the caps with their rows.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
  {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}

/-- **Rows family by family.**  Numbered families with the cores and collars of the caps, with rows
whose filled corners are off the body and off each other, give the data of rows of a round: the
caps, their rows and the bijection of the double points. -/
theorem IsStorey.exists_familyPlans (h : IsStorey J X C n P S) {N : ℕ} (g : Fin N ≃ P)
    (D' : ∀ a, PlumbedDiscs J M (g a).1.1)
    (hcore : ∀ a i x, (D' a).toFun i (x, 0) = (g a).1.2.toFun i (x, 0))
    (hcol : ∀ a i C₀, (g a).1.2.HasCollar i C₀ → (D' a).HasCollar i C₀)
    (hbal : ∀ a, (D' a).IsBalancedSelf) (Q : ∀ a, (D' a).CornerPlan) {G : Set M}
    (hfinX : ∀ a, Disjoint (Q a).fins G)
    (hfins : Pairwise fun a b => Disjoint (Q a).fins ((Q b).fins ∪ (D' b).support)) :
    ∃ (P' : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (plan : ∀ d : {d // d ∈ P'}, d.1.2.CornerPlan)
      (slot : (Σ a, {w // w ∈ (D' a).pairs}) ≃ Σ d : {d // d ∈ P'}, {w // w ∈ d.1.2.pairs}),
      IsStorey J X C n P' S ∧ storeyBody P' S = storeyBody P S ∧
      (⋃ d ∈ P', d.2.support) = (⋃ d ∈ P, d.2.support) ∧
      (∀ d, Disjoint (plan d).fins G) ∧
      (Pairwise fun d d' : {d // d ∈ P'} =>
        Disjoint (plan d).fins ((plan d').fins ∪ d'.1.2.support)) ∧
      (⋃ d, (plan d).fins) = (⋃ a, (Q a).fins) ∧
      ∀ k η, (plan (slot k).1).circle η (slot k).2.1 = (Q k.1).circle η k.2.1 := by
  classical
  set D'' : ∀ d : P, PlumbedDiscs J M d.1.1 :=
    Equiv.piCongrLeft (fun d : P => PlumbedDiscs J M d.1.1) g D'
  have hD'' : ∀ a, D'' (g a) = D' a :=
    fun a => Equiv.piCongrLeft_apply_apply (fun d : P => PlumbedDiscs J M d.1.1) g D' a
  have hcore'' : ∀ d i x, (D'' d).toFun i (x, 0) = d.1.2.toFun i (x, 0) := fun d => by
    obtain ⟨a, rfl⟩ := g.surjective d
    rw [hD'']
    exact hcore a
  set img : Fin N → Σ ι : Type u, PlumbedDiscs J M ι := fun a => ⟨(g a).1.1, D' a⟩
  have hrange : (range fun d : P => (⟨d.1.1, D'' d⟩ : Σ ι : Type u, PlumbedDiscs J M ι)) =
      range img := by
    rw [← g.surjective.range_comp (fun d : P =>
      (⟨d.1.1, D'' d⟩ : Σ ι : Type u, PlumbedDiscs J M ι))]
    exact congrArg range (funext fun a => by simp only [comp_apply, hD'']; rfl)
  have hcaps := h.congrCaps D'' hcore'' (fun d => by
    obtain ⟨a, rfl⟩ := g.surjective d
    rw [hD'']
    exact hcol a) fun d => by
    obtain ⟨a, rfl⟩ := g.surjective d
    rw [hD'']
    exact hbal a
  have hbody := storeyBody_range_eq (S := S) D'' hcore''
  rw [hrange] at hcaps hbody
  have hsupp : ∀ a, (D' a).support = (g a).1.2.support := fun a => iUnion_congr fun i =>
    image_congr fun x _ => hcore a i x
  -- families with a double point are not repeated
  have hinj : ∀ {a b}, img a = img b → Nonempty (g a).1.1 → a = b := fun {a b} he ⟨i⟩ => by
    by_contra hne
    have hopen : ∀ c, (⋃ i, (fun x => (D' c).toFun i (x, 0)) '' ball 0 1) =
        ⋃ i, (fun x => (g c).1.2.toFun i (x, 0)) '' ball 0 1 := fun c => iUnion_congr fun i =>
      image_congr fun x _ => hcore c i x
    have hd := h.caps_disjoint _ (g a).2 _ (g b).2 (Subtype.coe_injective.ne (g.injective.ne hne))
    rw [← hopen a, ← hopen b] at hd
    have hy : (D' a).toFun i (0, 0) ∈ ⋃ i, (fun x => (D' a).toFun i (x, 0)) '' ball 0 1 :=
      mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, rfl⟩
    refine disjoint_left.1 hd hy ((congrArg (fun d : Σ ι : Type u, PlumbedDiscs J M ι =>
      ⋃ i, (fun x => d.2.toFun i (x, 0)) '' ball 0 1) he).subset hy)
  choose num hnum using fun d : {d // d ∈ range img} => d.2
  let plan : ∀ d : {d // d ∈ range img}, d.1.2.CornerPlan := fun d =>
    cast (congrArg (fun p : Σ ι : Type u, PlumbedDiscs J M ι => p.2.CornerPlan) (hnum d))
      (Q (num d))
  have hspec : ∀ d, (⟨d.1, plan d⟩ : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.2.CornerPlan) =
      ⟨img (num d), Q (num d)⟩ := fun d => by
    rcases d with ⟨d, hd⟩
    refine (Sigma.ext (hnum ⟨d, hd⟩) ?_).symm
    simp only [plan]
    exact (cast_heq _ _).symm
  have hplan : ∀ (a : Fin N) (w : {w // w ∈ (D' a).pairs}),
      plan ⟨img a, a, rfl⟩ = Q a := fun a w => by
    have key : ∀ b (he : img b = img a), b = a →
        cast (congrArg (fun p : Σ ι : Type u, PlumbedDiscs J M ι => p.2.CornerPlan) he) (Q b) =
          Q a := by
      rintro b he rfl
      rfl
    exact key _ (hnum ⟨img a, a, rfl⟩)
      ((hinj (hnum ⟨img a, a, rfl⟩).symm ⟨w.1.1.1⟩).symm)
  have hfinseq : ∀ d, (plan d).fins = (Q (num d)).fins := fun d => congrArg
    (fun p : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.2.CornerPlan => p.2.fins) (hspec d)
  have hslot : Bijective fun k : Σ a, {w // w ∈ (D' a).pairs} =>
      (⟨⟨img k.1, k.1, rfl⟩, k.2⟩ : Σ d : {d // d ∈ range img}, {w // w ∈ d.1.2.pairs}) := by
    refine ⟨fun k l he => ?_, ?_⟩
    · obtain ⟨a, w⟩ := k
      obtain ⟨b, v⟩ := l
      obtain rfl : a = b :=
        hinj (congrArg (fun p => p.1.1) he) ⟨w.1.1.1⟩
      exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
    · rintro ⟨⟨_, a, rfl⟩, w⟩
      exact ⟨⟨a, w⟩, rfl⟩
  refine ⟨range img, plan, Equiv.ofBijective _ hslot, hcaps, hbody, ?_,
    fun d => hfinseq d ▸ hfinX _, fun d d' hne => ?_, ?_, fun k η => ?_⟩
  · refine subset_antisymm (iUnion₂_subset ?_) (iUnion₂_subset fun d hd => ?_)
    · rintro _ ⟨a, rfl⟩
      exact (hsupp a).subset.trans (subset_biUnion_of_mem (u := fun d => d.2.support) (g a).2)
    · obtain ⟨a, ha⟩ := g.surjective ⟨d, hd⟩
      obtain rfl : (g a).1 = d := congrArg Subtype.val ha
      exact (hsupp a).superset.trans
        (subset_biUnion_of_mem (u := fun d => d.2.support) (mem_range_self a : img a ∈ range img))
  · show Disjoint (plan d).fins ((plan d').fins ∪ d'.1.2.support)
    rw [hfinseq, hfinseq, show d'.1.2.support = (D' (num d')).support from congrArg
      (fun p : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.2.CornerPlan => p.1.2.support)
      (hspec d')]
    exact hfins fun he => hne (Subtype.ext ((hnum d).symm.trans (he ▸ hnum d')))
  · refine subset_antisymm (iUnion_subset fun d => (hfinseq d).subset.trans
      (subset_iUnion (fun a => (Q a).fins) _)) (iUnion_subset fun a y hy => ?_)
    obtain ⟨pq, hpq, -⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨⟨img a, a, rfl⟩, (hplan a ⟨pq, hpq⟩).symm ▸ hy⟩
  · show (plan ⟨img k.1, k.1, rfl⟩).circle η k.2.1 = _
    rw [hplan k.1 k.2]

end DiscEmbedding

end
