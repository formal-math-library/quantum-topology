/-
The families of bordisms over a simplex and their isomorphisms form a groupoid.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Nerve
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Transfer
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The groupoid of families of bordisms

The families of bordisms over a simplex are the objects of a groupoid, whose morphisms are the
isomorphisms of families.  The chains of isomorphisms are its nerve.

## Main definitions

* `HigherBord.FamilyKind.Families L l`: the families of the kind `L` over a simplex of dimension
  `l`, the objects of a groupoid.
* `HigherBord.FamilyKind.groupoid L`: the simplicial groupoid of these families.

## Main results

* `HigherBord.FamilyKind.nerveIso`: the chains of isomorphisms are the nerve of the simplicial
  groupoid.
-/

open CategoryTheory Opposite Simplicial Set

namespace HigherBord

variable {r n d l m N N' N'' : ℕ} {k : Fin d → ℕ} {ν Y : Type}

section Graph

variable {σ : PBordSimplex r n d k l} {f : verticalTuples ν σ.M → Y}
  {φ : Fin (N + 1) → Total r d l → PointInf d}
  {φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}

/-- A point of the graph of a chain of isomorphisms is determined by each of its members. -/
theorem injOn_chainGraph (hφ : ∀ i, IsReembedding σ (φ i) (φ' i)) (i : Fin (N + 1)) :
    InjOn (fun z : ChainPoint ν Y d N l => (z.1.1 i, z.1.2)) (chainGraph φ φ' f) := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
  have hx : q.1.1 = q'.1.1 := (hφ i).injective _ q.2.1 _ q'.2.1 (congrArg Prod.snd h :)
    (congrArg (fun z => z.1.1) h :)
  suffices q = q' by rw [this]
  refine Subtype.ext (Prod.ext hx (funext fun a => (hφ i).injOn_deriv q.2.1 (q.2.2 a)
    (hx ▸ q'.2.2 a) ?_))
  exact (congrFun (congrArg (fun z => z.1.2) h :) a : φ' i q.1.1 (q.1.2 a) = _).trans
    (congrArg (fun x => φ' i x (q'.1.2 a)) hx.symm)

/-- The points of a member of a chain of isomorphisms. -/
theorem image_chainGraph (φ : Fin (N + 1) → Total r d l → PointInf d)
    (φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d)
    (f : verticalTuples ν σ.M → Y) (i : Fin (N + 1)) :
    (fun z : ChainPoint ν Y d N l => ((z.1.1 i).1, z.1.2)) '' chainGraph φ φ' f =
      (fun x => (φ i x, x.2.2)) '' σ.M := by
  refine Set.ext fun a => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.1.1, q.2.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), hx, fun _ => zero_mem _⟩, rfl⟩, rfl⟩

/-- A chain of isomorphisms that begins with a family can be written as a chain of reembeddings of
that family. -/
theorem FamilyKind.Chain.exists_reembedding {L : FamilyKind n d k ν Y} {c : L.Chain 1 l}
    (hφ : ∀ i, IsReembedding σ (φ i) (φ' i)) (hI : σ.I = c.1.1) (i : Fin (N + 1))
    (h : ∀ z : ChainPoint ν Y d 0 l, z ∈ chainGraph (fun _ => φ i) (fun _ => φ' i) f ↔
      ∃ w ∈ c.1.2, (w.1.1 0, w.1.2, w.2) = (z.1.1 0, z.1.2, z.2)) :
    ∃ (ψ : Total r d l → PointInf d) (ψ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d),
      IsReembedding σ ψ ψ' ∧ chainGraph ![φ i, ψ] ![φ' i, ψ'] f = c.1.2 := by
  obtain ⟨s, τ, g, χ, χ', -, hχ, hI', hG⟩ := c.2
  have hinj := injOn_chainGraph (f := g) hχ 0
  have h₀ : (fun x => (φ i x, x.2.2)) '' σ.M = (fun y => (χ 0 y, y.2.2)) '' τ.M := by
    rw [← image_chainGraph (fun _ : Fin 1 => φ i) (fun _ => φ' i) f 0, ← image_chainGraph χ χ' g 0,
      hG]
    refine Set.ext fun a => ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := (h z).1 hz
      exact ⟨w, hw, Prod.ext (congrArg (fun b => b.1.1) hwz :) (congrArg (fun b => b.2.1) hwz :)⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨((fun _ => w.1.1 0, w.1.2), w.2), (h _).2 ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨θ, θ', hθ, hs⟩ := (hφ i).exists_transfer (hχ 0) h₀
  refine ⟨fun x => χ 1 (θ x), fun x v => χ' 1 (θ x) (θ' x v),
    (hφ i).transfer (hχ 0) (hI.trans hI'.symm) hθ hs (hχ 1), ?_⟩
  have key : chainGraph ![φ i, fun x => χ 1 (θ x)] ![φ' i, fun x v => χ' 1 (θ x) (θ' x v)] f ⊆
      c.1.2 := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hθ q.1.1 q.2.1
    let q' : verticalTuples ν τ.M := ⟨(θ q.1.1, fun a => θ' q.1.1 (q.1.2 a)), h₁, fun a =>
      (h₄ _ (q.2.2 a)).1⟩
    obtain ⟨w, hw, hwq⟩ := (h _).1 ⟨q, rfl⟩
    rw [← hG] at hw ⊢
    have h₅ : w = ((fun j => (χ j q'.1.1, fun a => χ' j q'.1.1 (q'.1.2 a)), q'.1.1.2.2), g q') := by
      refine hinj hw ⟨q', rfl⟩ (Prod.ext ((congrArg Prod.fst hwq :).trans (Prod.ext h₃.symm
        (funext fun a => (h₄ _ (q.2.2 a)).2.symm))) ((congrArg (fun b => b.2.1) hwq :).trans
          h₂.symm))
    refine ⟨q', Prod.ext (Prod.ext (funext fun j => ?_) h₂) ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact Prod.ext h₃ (funext fun a => (h₄ _ (q.2.2 a)).2)
      · rw [Fin.fin_one_eq_zero j]
        rfl
    · exact (congrArg Prod.snd h₅.symm).trans (congrArg (fun b => b.2.2) hwq)
  refine key.antisymm fun w hw => ?_
  obtain ⟨q, hq⟩ := (h ((fun _ => w.1.1 0, w.1.2), w.2)).2 ⟨w, hw, rfl⟩
  refine ⟨q, ?_⟩
  have h₁ := key ⟨q, rfl⟩
  rw [← hG] at hw h₁
  exact hinj h₁ hw (Prod.ext (congrArg (fun b => b.1.1 0) hq :) (congrArg (fun b => b.1.2) hq :))

end Graph

namespace FamilyKind

variable {L : FamilyKind n d k ν Y}

namespace Chain

/-- Some of the members of a chain of isomorphisms, with the isomorphisms between them. -/
def pull (p : L.Chain N l) (α : Fin (N' + 1) → Fin (N + 1)) : L.Chain N' l :=
  p.map (.reindex n k l α)

theorem mem_pull {p : L.Chain N l} {α : Fin (N' + 1) → Fin (N + 1)} {z : ChainPoint ν Y d N' l} :
    z ∈ (p.pull α).1.2 ↔ ∃ w ∈ p.1.2, ((w.1.1 ∘ α, w.1.2), w.2) = z :=
  Iff.rfl

theorem pull_pull (p : L.Chain N l) (α : Fin (N' + 1) → Fin (N + 1))
    (β : Fin (N'' + 1) → Fin (N' + 1)) : (p.pull α).pull β = p.pull (α ∘ β) :=
  map_map (fun _ _ => rfl) (fun _ _ _ => rfl) p

theorem pull_id (p : L.Chain N l) : p.pull id = p :=
  map_eq_self (fun _ _ => rfl) (fun _ _ _ => rfl) p

/-- A point of the graph of a chain of isomorphisms is determined by each of its members. -/
theorem injOn (p : L.Chain N l) (i : Fin (N + 1)) :
    InjOn (fun z : ChainPoint ν Y d N l => (z.1.1 i, z.1.2)) p.1.2 := by
  obtain ⟨r, σ, f, φ, φ', -, hφ, -, hG⟩ := p.2
  exact hG ▸ injOn_chainGraph hφ i

/-- A member of a chain of isomorphisms. -/
def member (p : L.Chain N l) (i : Fin (N + 1)) : L.Chain 0 l :=
  p.pull fun _ => i

theorem member_pull (p : L.Chain N l) (α : Fin (N' + 1) → Fin (N + 1)) (i : Fin (N' + 1)) :
    (p.pull α).member i = p.member (α i) :=
  p.pull_pull α _

theorem member_zero (p : L.Chain 0 l) : p.member 0 = p :=
  (congrArg p.pull (funext fun j => (Fin.fin_one_eq_zero j).symm)).trans p.pull_id

/-- Isomorphisms that begin with the same family are part of one chain of isomorphisms. -/
theorem exists_star (p : L.Chain 0 l) (c : Fin N → L.Chain 1 l) (h : ∀ i, (c i).member 0 = p) :
    ∃ q : L.Chain N l, q.member 0 = p ∧ ∀ i : Fin N, q.pull ![0, i.succ] = c i := by
  obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
  have hp : ∀ i, ∃ (ψ : Total r d l → PointInf d)
      (ψ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d),
      IsReembedding σ ψ ψ' ∧ chainGraph ![φ 0, ψ] ![φ' 0, ψ'] f = (c i).1.2 := fun i => by
    refine exists_reembedding hφ (hI.trans (congrArg (fun b => b.1.1) (h i).symm)) 0 fun z => ?_
    have h₁ : chainGraph (fun _ : Fin 1 => φ 0) (fun _ => φ' 0) f = ((c i).member 0).1.2 := by
      rw [h i, ← hG]
      exact congrArg₂ (chainGraph · · f) (funext fun j => by rw [Fin.fin_one_eq_zero j])
        (funext fun j => by rw [Fin.fin_one_eq_zero j])
    rw [h₁]
    refine mem_pull.trans (exists_congr fun w => and_congr_right fun _ => ⟨?_, fun hw => ?_⟩)
    · rintro rfl
      rfl
    · refine Prod.ext (Prod.ext (funext fun j => ?_) (congrArg (fun b => b.2.1) hw :))
        (congrArg (fun b => b.2.2) hw :)
      rw [Fin.fin_one_eq_zero j]
      exact (congrArg Prod.fst hw :)
  choose ψ ψ' hψ hψG using hp
  let q : L.Chain N l := ⟨(p.1.1, chainGraph (Fin.cons (φ 0) ψ) (Fin.cons (φ' 0) ψ') f),
    r, σ, f, _, _, hf, Fin.cases (hφ 0) hψ, hI, rfl⟩
  refine ⟨q, Subtype.ext (Prod.ext rfl ?_), fun i => Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [← hG]
    exact (range_comp _ _).symm.trans (congrArg range (funext fun q => Prod.ext (Prod.ext
      (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl) rfl) rfl))
  · exact congrArg (fun b => b.1.1) (h i).symm
  · rw [← hψG i]
    exact (range_comp _ _).symm.trans (congrArg range (funext fun q => Prod.ext (Prod.ext
      (funext fun j => by refine Fin.cases rfl (fun j => ?_) j; rw [Fin.fin_one_eq_zero j]; rfl)
        rfl) rfl))

theorem mem_pull_pair {p : L.Chain N l} {i j : Fin (N + 1)} {a b : PointInf d × (ν → PointInf d)}
    {t : ExtSimplex l} {y : Y} : (((![a, b], t), y) : ChainPoint ν Y d 1 l) ∈ (p.pull ![i, j]).1.2 ↔
      ∃ w ∈ p.1.2, w.1.1 i = a ∧ w.1.1 j = b ∧ w.1.2 = t ∧ w.2 = y := by
  refine mem_pull.trans (exists_congr fun w => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩)
  · exact ⟨congrArg (fun z => z.1.1 0) h, congrArg (fun z => z.1.1 1) h,
      congrArg (fun z => z.1.2) h, congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact Prod.ext (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl) rfl

theorem eta (z : ChainPoint ν Y d 1 l) : ((![z.1.1 0, z.1.1 1], z.1.2), z.2) = z :=
  Prod.ext (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl) rfl

/-- The points of the graph of the composite of two isomorphisms of families. -/
def compGraph (c c' : L.Chain 1 l) : Set (ChainPoint ν Y d 1 l) :=
  {z | ∃ u, ((![z.1.1 0, u], z.1.2), z.2) ∈ c.1.2 ∧ ((![u, z.1.1 1], z.1.2), z.2) ∈ c'.1.2}

theorem compGraph_pull (p : L.Chain N l) (i j h : Fin (N + 1)) :
    compGraph (p.pull ![i, j]) (p.pull ![j, h]) = (p.pull ![i, h]).1.2 := by
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨u, h₁, h₂⟩
    obtain ⟨w, hw, h₃, h₄, h₅, h₆⟩ := mem_pull_pair.1 h₁
    obtain ⟨w', hw', h₇, h₈, h₉, -⟩ := mem_pull_pair.1 h₂
    obtain rfl := p.injOn j hw hw' (Prod.ext (h₄.trans h₇.symm) (h₅.trans h₉.symm))
    exact eta z ▸ mem_pull_pair.2 ⟨w, hw, h₃, h₈, h₅, h₆⟩
  · rw [← eta z] at hz
    obtain ⟨w, hw, h₁, h₂, h₃, h₄⟩ := mem_pull_pair.1 hz
    exact ⟨w.1.1 j, mem_pull_pair.2 ⟨w, hw, h₁, rfl, h₃, h₄⟩,
      mem_pull_pair.2 ⟨w, hw, rfl, h₂, h₃, h₄⟩⟩

theorem pull_pair (p : L.Chain N l) (α : Fin (N' + 1) → Fin (N + 1)) (i j : Fin (N' + 1)) :
    (p.pull α).pull ![i, j] = p.pull ![α i, α j] :=
  (p.pull_pull α _).trans (congrArg p.pull (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

theorem pull_pair_self (c : L.Chain 1 l) : c.pull ![0, 1] = c := by
  rw [show (![0, 1] : Fin 2 → Fin 2) = id from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), pull_id]

/-- A chain of isomorphisms is determined by its isomorphisms from one member. -/
theorem ext_pull {p q : L.Chain N l} (j : Fin (N + 1)) (h : ∀ i, p.pull ![j, i] = q.pull ![j, i]) :
    p = q := by
  have key : ∀ {p q : L.Chain N l}, (∀ i, p.pull ![j, i] = q.pull ![j, i]) → p.1.2 ⊆ q.1.2 :=
    fun {p q} h w hw => by
      have h₁ : ∀ i, ∃ u ∈ q.1.2, u.1.1 j = w.1.1 j ∧ u.1.1 i = w.1.1 i ∧ u.1.2 = w.1.2 ∧
          u.2 = w.2 := fun i => mem_pull_pair.1 (h i ▸ mem_pull_pair.2 ⟨w, hw, rfl, rfl, rfl, rfl⟩)
      obtain ⟨u, hu, h₂, -, h₃, h₄⟩ := h₁ j
      refine (Prod.ext (Prod.ext (funext fun i => ?_) h₃) h₄ : u = w) ▸ hu
      obtain ⟨v, hv, h₅, h₆, h₇, -⟩ := h₁ i
      rw [← h₆, q.injOn j hu hv (Prod.ext (h₂.trans h₅.symm) (h₃.trans h₇.symm))]
  exact Subtype.ext (Prod.ext (congrArg (fun c => c.1.1) (h j))
    ((key h).antisymm (key fun i => (h i).symm)))

/-- Two isomorphisms in a row are part of a chain. -/
theorem exists_pair (c c' : L.Chain 1 l) (h : c.member 1 = c'.member 0) :
    ∃ q : L.Chain 2 l, q.pull ![0, 1] = c ∧ q.pull ![1, 2] = c' := by
  obtain ⟨q, -, hq⟩ := exists_star (c.member 1) ![c.pull ![1, 0], c'] <| Fin.forall_fin_two.2
    ⟨c.member_pull _ _, h.symm⟩
  refine ⟨q.pull ![1, 0, 2], (q.pull_pair _ _ _).trans ?_, (q.pull_pair _ _ _).trans (hq 1)⟩
  have h₁ : (q.pull ![0, 1]).pull ![1, 0] = (c.pull ![1, 0]).pull ![1, 0] :=
    congrArg (pull · _) (hq 0)
  rw [pull_pair, pull_pair] at h₁
  exact h₁.trans c.pull_pair_self

/-- The composite of two isomorphisms of families. -/
def comp (c c' : L.Chain 1 l) (h : c.member 1 = c'.member 0) : L.Chain 1 l :=
  ⟨(c.1.1, compGraph c c'), by
    obtain ⟨q, rfl, rfl⟩ := exists_pair c c' h
    exact (compGraph_pull q 0 1 2) ▸ (q.pull ![0, 2]).2⟩

theorem comp_pull (p : L.Chain N l) (i j h : Fin (N + 1))
    (h' : (p.pull ![i, j]).member 1 = (p.pull ![j, h]).member 0) :
    (p.pull ![i, j]).comp (p.pull ![j, h]) h' = p.pull ![i, h] :=
  Subtype.ext (Prod.ext rfl (compGraph_pull p i j h))

theorem member_comp (c c' : L.Chain 1 l) (h : c.member 1 = c'.member 0) :
    (c.comp c' h).member 0 = c.member 0 ∧ (c.comp c' h).member 1 = c'.member 1 := by
  obtain ⟨q, rfl, rfl⟩ := exists_pair c c' h
  rw [comp_pull]
  simp only [member_pull]
  exact ⟨rfl, rfl⟩

end Chain

variable (L) in
/-- The families of bordisms of the kind `L` over a simplex. -/
abbrev Families (l : ℕ) : Type := L.Chain 0 l

/-- The families of bordisms over a simplex and their isomorphisms form a groupoid. -/
instance (l : ℕ) : Groupoid (L.Families l) where
  Hom p q := {c : L.Chain 1 l // c.member 0 = p ∧ c.member 1 = q}
  id p := ⟨Chain.pull p ![0, 0], (Chain.member_pull _ _ _).trans (Chain.member_zero p),
    (Chain.member_pull _ _ _).trans (Chain.member_zero p)⟩
  comp c c' := ⟨c.1.comp c'.1 (c.2.2.trans c'.2.1.symm),
    (c.1.member_comp c'.1 _).1.trans c.2.1, (c.1.member_comp c'.1 _).2.trans c'.2.2⟩
  id_comp := by
    rintro _ _ ⟨c, rfl, rfl⟩
    have h := c.compGraph_pull 0 0 1
    rw [c.pull_pair_self, ← c.pull_pair (fun _ : Fin 1 => 0) 0 0] at h
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h))
  comp_id := by
    rintro _ _ ⟨c, rfl, rfl⟩
    have h := c.compGraph_pull 0 1 1
    rw [c.pull_pair_self, ← c.pull_pair (fun _ : Fin 1 => 1) 0 0] at h
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h))
  assoc c₁ c₂ c₃ := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (Set.ext fun z => ⟨?_, ?_⟩)))
    · rintro ⟨u, ⟨v, h₁, h₂⟩, h₃⟩
      exact ⟨v, h₁, u, h₂, h₃⟩
    · rintro ⟨v, h₁, u, h₂, h₃⟩
      exact ⟨u, ⟨v, h₁, h₂⟩, h₃⟩
  inv c := ⟨c.1.pull ![1, 0], (c.1.member_pull _ _).trans c.2.2, (c.1.member_pull _ _).trans c.2.1⟩
  inv_comp := by
    rintro _ _ ⟨c, rfl, rfl⟩
    have h := c.compGraph_pull 1 0 1
    rw [c.pull_pair_self, ← c.pull_pair (fun _ : Fin 1 => 1) 0 0] at h
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h))
  comp_inv := by
    rintro _ _ ⟨c, rfl, rfl⟩
    have h := c.compGraph_pull 0 1 0
    rw [c.pull_pair_self, ← c.pull_pair (fun _ : Fin 1 => 0) 0 0] at h
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h))

namespace Families

/-- Functors to the groupoid agree when their isomorphisms agree. -/
theorem functor_ext {C : Type*} [Category* C] {F G : C ⥤ L.Families l}
    (h : ∀ {a b : C} (f : a ⟶ b), (F.map f).1 = (G.map f).1) : F = G := by
  have hobj : ∀ a, F.obj a = G.obj a := fun a => (F.map (𝟙 a)).2.1.symm.trans
    ((congrArg (Chain.member · 0) (h (𝟙 a))).trans (G.map (𝟙 a)).2.1)
  have key : ∀ {a b a' b' : L.Families l} (ha : a = a') (hb : b' = b) (c : a' ⟶ b'),
      (eqToHom ha ≫ c ≫ eqToHom hb).1 = c.1 := by
    rintro a b _ _ rfl rfl c
    simp
  exact CategoryTheory.Functor.ext hobj fun a b f => Subtype.ext
    ((h f).trans (key _ _ (G.map f)).symm)

/-- The morphisms of the groupoid in a chain of isomorphisms. -/
def arrows (p : L.Chain N l) : ComposableArrows (L.Families l) N where
  obj i := p.member i
  map {i j} _ := ⟨p.pull ![i, j], p.member_pull _ _, p.member_pull _ _⟩
  map_id i := Subtype.ext (p.pull_pair (fun _ : Fin 1 => i) 0 0).symm
  map_comp {i j h} _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (p.compGraph_pull i j h).symm))

/-- **The chains of isomorphisms** of families of bordisms are the chains of morphisms of the
groupoid. -/
theorem bijective_arrows : Function.Bijective (arrows : L.Chain N l → _) := by
  refine ⟨fun p q h => Chain.ext_pull 0 fun i =>
    congrArg (fun F => (F.map (homOfLE (Fin.zero_le i))).1) h, fun F => ?_⟩
  obtain ⟨q, -, hq⟩ := Chain.exists_star (F.obj 0) (fun i => (F.map (homOfLE (Fin.zero_le i))).1)
    fun i => (F.map (homOfLE (Fin.zero_le i))).2.1
  refine ⟨q.pull Fin.succ, functor_ext fun {i j} f => (q.pull_pair _ _ _).trans ?_⟩
  have h : F.map f = Groupoid.inv (F.map (homOfLE (Fin.zero_le i))) ≫
      F.map (homOfLE (Fin.zero_le j)) := by
    rw [show homOfLE (Fin.zero_le j) = homOfLE (Fin.zero_le i) ≫ f from rfl, F.map_comp,
      ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  rw [h]
  refine Subtype.ext (Prod.ext (congrArg (fun c => c.1.1) (hq i)) ?_)
  refine (q.compGraph_pull i.succ 0 j.succ).symm.trans (congrArg₂ Chain.compGraph ?_ (hq j))
  exact (q.pull_pair ![0, i.succ] 1 0).symm.trans (congrArg (Chain.pull · ![1, 0]) (hq i))

/-- The families over a simplex and their isomorphisms, pulled back to another simplex. -/
def pullback (L : FamilyKind n d k ν Y) (e : Fin (m + 1) → Fin (l + 1)) :
    L.Families l ⥤ L.Families m where
  obj p := p.spatial e
  map {p q} c := ⟨c.1.spatial e, by
    obtain ⟨c, rfl, rfl⟩ := c
    exact ⟨(Chain.spatial_map (fun _ => rfl) (fun _ => rfl) c).symm,
      (Chain.spatial_map (fun _ => rfl) (fun _ => rfl) c).symm⟩⟩
  map_id p := Subtype.ext (Chain.spatial_map (fun _ => rfl) (fun _ => rfl) p)
  map_comp c c' := rfl

end Families

variable (L)

/-- The simplicial groupoid of families of bordisms. -/
def groupoid : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj l := Cat.of (L.Families l.unop.len)
  map e := (Families.pullback L e.unop.toOrderHom).toCatHom
  map_id _ := congrArg Functor.toCatHom (Families.functor_ext fun c => Chain.spatial_id c.1)
  map_comp e e' := congrArg Functor.toCatHom (Families.functor_ext fun c =>
    Chain.spatial_comp e'.unop.toOrderHom e.unop.toOrderHom c.1)

/-- **The nerve of the simplicial groupoid** of families of bordisms consists of the chains of
isomorphisms. -/
noncomputable def nerveIso : L.nerve.flip ≅ L.groupoid ⋙ nerveFunctor :=
  NatIso.ofComponents (fun l => NatIso.ofComponents (fun N => (Equiv.ofBijective _
    (Families.bijective_arrows (L := L) (N := N.unop.len) (l := l.unop.len))).toIso) fun α => by
      refine ConcreteCategory.hom_ext _ _ fun p => ?_
      exact Families.functor_ext fun _ => Chain.pull_pair p α.unop.toOrderHom _ _) fun e => by
    ext N p : 4
    exact Families.functor_ext fun _ =>
      (Chain.spatial_map (fun _ => rfl) (fun _ => rfl) p).symm

end FamilyKind

end HigherBord
