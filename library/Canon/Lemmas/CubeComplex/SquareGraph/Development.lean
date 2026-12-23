/-
The universal cover of a square graph and the trivial-monodromy criterion.
-/
import Canon.Lemmas.CubeComplex.SquareGraph.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Basic

/-!
# Developing a square graph

Over a base vertex `w`, the reduced paths from `v` to `w` up to swaps form the fibre over `v` of
the universal cover. Putting an edge in front, with a cancellation where possible, is a bijection
between fibres, compatibly with the squares. When every such system of bijections has trivial
monodromy, as for a simply connected complex, each fibre is a single point: any two reduced
paths between two vertices differ by swaps.

## Main results

* `CubeComplex.SquareGraph.Push.exists`, `Push.unique`, `Push.square`: the edge bijections.
* `CubeComplex.SquareGraph.IsSimplyConnected.isDeveloped`: reduced paths exist and are unique.
-/

universe u v

namespace CubeComplex.SquareGraph

variable {V : Type u} {E : Type v} (S : SquareGraph V E)

/-- `Push x p r`: the reduced path `r` is `x` followed by `p`, after a cancellation if there is
one. -/
def Push (x : E) (p r : List E) : Prop :=
  (S.Reduced (x :: p) ∧ S.Swaps r (x :: p)) ∨ S.Swaps p (S.rev x :: r)

variable {S}

/-- An edge can be pushed in front of every reduced path. -/
theorem Push.exists (x : E) {p : List E} (hp : S.Reduced p) : ∃ r, S.Push x p r := by
  by_cases h : S.First p (S.rev x)
  · exact h.imp fun r hr => Or.inr hr
  · exact ⟨x :: p, Or.inl ⟨⟨hp, h⟩, Swaps.refl _⟩⟩

/-- The result of pushing is unique up to swaps. -/
theorem Push.unique {x : E} {p p' r r' : List E} (hp : S.Swaps p p') (h : S.Push x p r)
    (h' : S.Push x p' r') : S.Swaps r r' := by
  rcases h with ⟨hx, hr⟩ | hr <;> rcases h' with ⟨hx', hr'⟩ | hr'
  · exact hr.trans ((Swaps.cons x hp).trans hr'.symm)
  · exact absurd ⟨r', hp.trans hr'⟩ hx.2
  · exact absurd ⟨r, hp.symm.trans hr⟩ hx'.2
  · rcases (hr.symm.trans (hp.trans hr')).cancel with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd rfl (S.adj_ne h)

/-- Pushing keeps paths reduced. -/
theorem Push.reduced {x : E} {p r : List E} (hp : S.Reduced p) (h : S.Push x p r) :
    S.Reduced r := by
  rcases h with ⟨hx, hr⟩ | hr
  · exact hx.swaps hr.symm
  · exact (hp.swaps hr).tail

/-- A pushed path starts where the edge starts. -/
theorem Push.isPath {x : E} {p r : List E} {w : V} (hp : S.IsPath (S.target x) p w)
    (h : S.Push x p r) : S.IsPath (S.origin x) r w := by
  rcases h with ⟨-, hr⟩ | hr
  · exact (IsPath.cons hp).swaps hr.symm
  · have := (hp.swaps hr).tail.2
    rwa [S.target_rev] at this

/-- Pushing the reversed edge undoes pushing an edge. -/
theorem Push.rev {x : E} {p r : List E} (hp : S.Reduced p) (h : S.Push x p r) :
    S.Push (S.rev x) r p := by
  rcases h with ⟨-, hr⟩ | hr
  · exact Or.inr (by rwa [S.rev_rev])
  · exact Or.inl ⟨hp.swaps hr, hr⟩

/-- Pushing along the two ways round a square gives the same. -/
theorem Push.square {a b : E} (hab : S.Adj a b) {p r t r' t' : List E} (hp : S.Reduced p)
    (h₁ : S.Push (S.slide a b) p r) (h₂ : S.Push a r t) (h₁' : S.Push (S.slide b a) p r')
    (h₂' : S.Push b r' t') : S.Swaps t t' := by
  have hba := S.adj_symm hab
  suffices h : ∃ r₀ t₀, S.Push (S.slide b a) p r₀ ∧ S.Push b r₀ t₀ ∧ S.Swaps t t₀ by
    obtain ⟨r₀, t₀, h₁₀, h₂₀, ht⟩ := h
    exact ht.trans (h₂₀.unique (h₁₀.unique (Swaps.refl p) h₁') h₂')
  have hrr := h₁.reduced hp
  rcases h₁ with ⟨hx, hr⟩ | hr <;> rcases h₂ with ⟨hy, ht⟩ | ht
  · have h := (hy.swaps (Swaps.cons a hr)).swap (Swap.square p hab)
    exact ⟨_, _, Or.inl ⟨h.tail, Swaps.refl _⟩, Or.inl ⟨h, Swaps.refl _⟩,
      ht.trans ((Swaps.cons a hr).trans (Swaps.of_square hab p))⟩
  · rcases (hr.symm.trans ht).cancel with ⟨he, -⟩ | ⟨-, z, hz, hz'⟩
    · exact absurd he (S.adj_ne (S.adj_rev_slide hab)).symm
    · rw [S.slide_slide_rev hab] at hz
      rw [S.slide_rev_slide hab] at hz'
      exact ⟨z, b :: z, Or.inr hz, Or.inl ⟨(hrr.swaps ht).tail.swaps hz', Swaps.refl _⟩, hz'⟩
  · by_cases hf : S.First p (S.rev (S.slide b a))
    · obtain ⟨q, hq⟩ := hf
      have hadj := S.adj_rev_slide_rev_slide hab
      rcases (hr.symm.trans hq).cancel with ⟨he, -⟩ | ⟨-, z, hz, -⟩
      · exact absurd he (S.adj_ne hadj)
      · have e := S.slide_rev_slide (S.adj_symm (S.adj_rev_slide hab))
        rw [S.slide_slide_rev hab] at e
        rw [e] at hz
        exact absurd ⟨z, hz⟩ hy.2
    · refine ⟨_, a :: r, Or.inl ⟨⟨hp, hf⟩, Swaps.refl _⟩, Or.inr ?_, ht⟩
      refine (Swaps.cons _ hr).trans ?_
      have h := Swaps.of_square (S.adj_symm (S.adj_rev_slide hba)) r
      rwa [S.slide_slide_rev hba, S.slide_rev_slide hba] at h
  · have hadj := S.adj_rev_slide_rev_slide hab
    refine ⟨S.rev b :: t, t, Or.inr ?_, Or.inr (Swaps.refl _), Swaps.refl _⟩
    refine (hr.trans (Swaps.cons _ ht)).trans ?_
    have e₁ := S.slide_rev_slide (S.adj_symm (S.adj_rev_slide hab))
    rw [S.slide_slide_rev hab] at e₁
    have e₂ := S.slide_rev_slide (S.adj_symm (S.adj_rev_slide hba))
    rw [S.slide_slide_rev hba] at e₂
    have h := Swaps.of_square hadj t
    rwa [e₁, e₂] at h

variable (S)

/-- Swaps as an equivalence of the reduced paths from `v` to `w`. -/
@[reducible]
def fibreSetoid (w v : V) : Setoid {p : List E // S.IsPath v p w ∧ S.Reduced p} where
  r p q := S.Swaps p.1 q.1
  iseqv := ⟨fun p => Swaps.refl p.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The fibre over `v` of the universal cover based at `w`. -/
def Fibre (w v : V) : Type v :=
  Quotient (S.fibreSetoid w v)

variable {S}

/-- The class of a reduced path. -/
def Fibre.mk {w v : V} (p : List E) (h : S.IsPath v p w) (h' : S.Reduced p) : S.Fibre w v :=
  Quotient.mk _ ⟨p, h, h'⟩

theorem Fibre.mk_eq_mk {w v : V} {p q : List E} {h : S.IsPath v p w} {h' : S.Reduced p}
    {k : S.IsPath v q w} {k' : S.Reduced q} :
    Fibre.mk p h h' = Fibre.mk q k k' ↔ S.Swaps p q :=
  Quotient.eq

variable (S)

/-- Putting an edge in front, between the fibres over its ends. -/
noncomputable def pushFun (w : V) (x : E) : S.Fibre w (S.target x) → S.Fibre w (S.origin x) :=
  Quotient.lift
    (fun p => Fibre.mk (Push.exists x p.2.2).choose
      ((Push.exists x p.2.2).choose_spec.isPath p.2.1)
      ((Push.exists x p.2.2).choose_spec.reduced p.2.2))
    fun p q h => Fibre.mk_eq_mk.2 <|
      Push.unique h (Push.exists x p.2.2).choose_spec (Push.exists x q.2.2).choose_spec

variable {S}

theorem pushFun_mk {w : V} {x : E} {p r : List E} (h : S.IsPath (S.target x) p w)
    (h' : S.Reduced p) (hr : S.Push x p r) :
    S.pushFun w x (Fibre.mk p h h') = Fibre.mk r (hr.isPath h) (hr.reduced h') :=
  (Fibre.mk_eq_mk (h := (Push.exists x h').choose_spec.isPath h)
    (h' := (Push.exists x h').choose_spec.reduced h')).2 <|
    Push.unique (Swaps.refl p) (Push.exists x h').choose_spec hr

theorem Fibre.ind {w v : V} {motive : S.Fibre w v → Prop}
    (h : ∀ p hp hp', motive (Fibre.mk p hp hp')) (x : S.Fibre w v) : motive x :=
  Quotient.ind (fun p => h p.1 p.2.1 p.2.2) x

theorem pushFun_bijective (w : V) (x : E) : Function.Bijective (S.pushFun w x) := by
  refine ⟨fun α β => ?_, fun γ => ?_⟩
  · induction α using Fibre.ind with
    | h p hp hp' =>
    induction β using Fibre.ind with
    | h q hq hq' =>
    obtain ⟨r, hr⟩ := Push.exists x hp'
    obtain ⟨r', hr'⟩ := Push.exists x hq'
    rw [pushFun_mk hp hp' hr, pushFun_mk hq hq' hr', Fibre.mk_eq_mk, Fibre.mk_eq_mk]
    exact fun h => Push.unique h (hr.rev hp') (hr'.rev hq')
  · induction γ using Fibre.ind with
    | h r hr hr' =>
    obtain ⟨p, hp⟩ := Push.exists (S.rev x) hr'
    have hpath : S.IsPath (S.target x) p w := hp.isPath (by rwa [S.target_rev])
    refine ⟨Fibre.mk p hpath (hp.reduced hr'), ?_⟩
    have hback := hp.rev hr'
    rw [S.rev_rev] at hback
    rw [pushFun_mk _ _ hback]

variable (S)

/-- Every compatible system of group elements on the edges comes from one on the vertices, and
the graph is connected. -/
structure IsSimplyConnected : Prop where
  /-- Two vertices are joined by a path. -/
  connected : ∀ v w, ∃ p, S.IsPath v p w
  /-- Labels of the edges with trivial product around each square have a potential. -/
  exists_potential : ∀ (G : Type v) [Group G] (lab : E → G),
    (∀ a, lab (S.rev a) = (lab a)⁻¹) →
    (∀ a b, S.Adj a b → lab a * lab (S.slide a b) = lab b * lab (S.slide b a)) →
    ∃ δ : V → G, ∀ a, δ (S.target a) = δ (S.origin a) * lab a

/-- Any two vertices are joined by a reduced path, and any two of these differ by swaps. -/
structure IsDeveloped : Prop where
  /-- A reduced path between two vertices. -/
  exists_reduced : ∀ v w, ∃ p, S.IsPath v p w ∧ S.Reduced p
  /-- Its uniqueness. -/
  unique : ∀ {v w p q}, S.IsPath v p w → S.Reduced p → S.IsPath v q w → S.Reduced q → S.Swaps p q

variable {S}

/-- **Trivial monodromy develops the graph.** In a simply connected square graph any two
vertices are joined by exactly one reduced path up to swaps. -/
theorem IsSimplyConnected.isDeveloped (hS : S.IsSimplyConnected) : S.IsDeveloped := by
  suffices key : ∀ w, ∃ sec : ∀ v, S.Fibre w v,
      ∀ v p (hp : S.IsPath v p w) (hp' : S.Reduced p), Fibre.mk p hp hp' = sec v by
    refine ⟨fun v w => ?_, fun {v w p q} hp hp' hq hq' => ?_⟩
    · obtain ⟨sec, -⟩ := key w
      induction sec v using Fibre.ind with
      | h p hp hp' => exact ⟨p, hp, hp'⟩
    · obtain ⟨sec, h⟩ := key w
      exact Fibre.mk_eq_mk.1 ((h v p hp hp').trans (h v q hq hq').symm)
  intro w
  let push : ∀ a, S.Fibre w (S.target a) ≃ S.Fibre w (S.origin a) := fun a =>
    Equiv.ofBijective _ (pushFun_bijective w a)
  have hT : ∀ v, Nonempty (S.Fibre w v ≃ S.Fibre w w) := by
    intro v
    obtain ⟨p, hp⟩ := hS.connected v w
    induction hp with
    | nil v => exact ⟨Equiv.refl _⟩
    | @cons a p w' _ ih => exact ih.elim fun e => ⟨(push a).symm.trans e⟩
  let T : ∀ v, S.Fibre w v ≃ S.Fibre w w := fun v => (hT v).some
  let lab : E → Equiv.Perm (S.Fibre w w) := fun a =>
    ((T (S.target a)).symm.trans (push a)).trans (T (S.origin a))
  have hTT : ∀ v v' (e : v = v') p (hp : S.IsPath v p w) (hp' : S.Reduced p),
      (T v').symm (T v (Fibre.mk p hp hp')) = Fibre.mk p (e ▸ hp) hp' := by
    rintro v _ rfl p hp hp'
    rw [Equiv.symm_apply_apply]
  have hlab : ∀ a p r (hp : S.IsPath (S.target a) p w) (hp' : S.Reduced p) (hr : S.Push a p r),
      lab a (T (S.target a) (Fibre.mk p hp hp')) =
        T (S.origin a) (Fibre.mk r (hr.isPath hp) (hr.reduced hp')) := by
    intro a p r hp hp' hr
    simp only [lab, push, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
      pushFun_mk hp hp' hr]
  have hrev : ∀ a, lab (S.rev a) = (lab a)⁻¹ := by
    refine fun a => eq_inv_of_mul_eq_one_left (Equiv.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := (T (S.target a)).surjective x
    induction y using Fibre.ind with
    | h p hp hp' =>
    obtain ⟨r, hr⟩ := Push.exists a hp'
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hlab a p r hp hp' hr]
    have hpath : S.IsPath (S.target (S.rev a)) r w := by
      rw [S.target_rev]
      exact hr.isPath hp
    have e := hTT _ _ (S.target_rev a).symm r (hr.isPath hp) (hr.reduced hp')
    rw [← (T (S.target (S.rev a))).apply_symm_apply (T (S.origin a) _), e,
      hlab _ r p hpath (hr.reduced hp') (hr.rev hp')]
    rfl
  have hsq : ∀ a b, S.Adj a b →
      lab a * lab (S.slide a b) = lab b * lab (S.slide b a) := by
    refine fun a b hab => Equiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (T (S.target (S.slide a b))).surjective x
    induction y using Fibre.ind with
    | h p hp hp' =>
    obtain ⟨r, hr⟩ := Push.exists (S.slide a b) hp'
    obtain ⟨t, ht⟩ := Push.exists a (hr.reduced hp')
    obtain ⟨r', hr'⟩ := Push.exists (S.slide b a) hp'
    obtain ⟨t', ht'⟩ := Push.exists b (hr'.reduced hp')
    have hba := S.adj_symm hab
    have hp₂ : S.IsPath (S.target (S.slide b a)) p w := by
      rw [target, ← S.slide_target hab]
      exact hp
    have hr₁ : S.IsPath (S.target a) r w := by
      rw [target, ← S.slide_origin hab]
      exact hr.isPath hp
    have hr₂ : S.IsPath (S.target b) r' w := by
      rw [target, ← S.slide_origin hba]
      exact hr'.isPath hp₂
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hlab _ p r hp hp' hr,
      ← (T (S.target a)).apply_symm_apply (T _ _),
      hTT _ _ (show _ = S.target a from S.slide_origin hab) r (hr.isPath hp) (hr.reduced hp'),
      hlab _ r t hr₁ (hr.reduced hp') ht,
      ← (T (S.target (S.slide b a))).apply_symm_apply (T (S.target (S.slide a b)) _),
      hTT _ _ (show S.target (S.slide a b) = S.target (S.slide b a) from S.slide_target hab) p hp hp', hlab _ p r' hp₂ hp' hr',
      ← (T (S.target b)).apply_symm_apply (T (S.origin (S.slide b a)) _),
      hTT _ _ (show _ = S.target b from S.slide_origin hba) r' (hr'.isPath hp₂) (hr'.reduced hp'),
      hlab _ r' t' hr₂ (hr'.reduced hp') ht']
    have hs : S.Swaps t t' := Push.square hab hp' hr ht hr' ht'
    have e : S.origin a = S.origin b := S.adj_origin hab
    rw [← (T (S.origin b)).apply_symm_apply (T (S.origin a) _),
      hTT _ _ e t (ht.isPath hr₁) (ht.reduced (hr.reduced hp'))]
    exact congrArg _ (Fibre.mk_eq_mk.2 hs)
  obtain ⟨δ, hδ⟩ := hS.exists_potential (Equiv.Perm (S.Fibre w w)) lab hrev hsq
  refine ⟨fun v => (T v).symm ((δ v)⁻¹ (δ w (T w (Fibre.mk [] (IsPath.nil w) trivial)))),
    fun v₀ p₀ hp₀ hp₀' => ?_⟩
  suffices key : ∀ v p u (hp : S.IsPath v p u) (e : u = w) (hp' : S.Reduced p),
      Fibre.mk p (e ▸ hp) hp' = (T v).symm
        ((δ v)⁻¹ (δ w (T w (Fibre.mk [] (IsPath.nil w) trivial)))) from key v₀ p₀ w hp₀ rfl hp₀'
  intro v p u hp
  induction hp with
  | nil v =>
    rintro rfl hp'
    simp
  | @cons a p w' hp ih =>
    rintro rfl hp'
    have ht := ih rfl hp'.tail
    have hpush : S.Push a p (a :: p) := Or.inl ⟨hp', Swaps.refl _⟩
    have h := hlab a p (a :: p) hp hp'.tail hpush
    rw [ht, Equiv.apply_symm_apply, hδ a, mul_inv_rev, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact ((Equiv.symm_apply_eq _).2 h).symm

end CubeComplex.SquareGraph
