import Canon.Bridge.Proofs.HigherBord.Families.Topological
import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing

/-!
# Framed tuples over a space of parameters

A framing of a tuple of families over a space of parameters is a basis of the vertical tangent
spaces of the union of its members, continuous in the point and the parameter. Framed tuples pull
back and glue; over topological simplices they are the simplices of the space of framed bordisms.

## Main definitions

* `HigherBord.ParamFraming`: the framings.
* `HigherBord.FramedParamFamily n m k P`: the framed tuples.
* `HigherBord.FramedParamFamily.topologicalEquiv`: the correspondence over topological simplices.

## Main results

* `HigherBord.FramedParamFamily.exists_glue`: gluing along a finite closed cover.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace HigherBord

variable {n m : ℕ} {k : Fin n → ℕ} {P P' P'' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P'']

/-- A framing of a family of `n`-manifolds in `ℝ^∞ × ℝ^n` over a space of parameters. -/
@[ext]
structure ParamFraming (T : Set (Canon.Bordism.Ambient n × P)) where
  /-- The vectors of the framing. -/
  vec : T → Fin n → Canon.Bordism.Ambient n
  continuous_vec : Continuous vec
  linearIndependent : ∀ p, LinearIndependent ℝ (vec p)
  span_eq : ∀ p : T, Submodule.span ℝ (range (vec p)) = paramTangent T p.1

/-- A framed tuple of families over a space of parameters. -/
abbrev FramedParamFamily (n m : ℕ) (k : Fin n → ℕ) (P : Type) [TopologicalSpace P] : Type :=
  Σ F : ParamFamily n n m k P, ParamFraming F.total

theorem ParamFamily.total_pull (F : ParamFamily n n m k P) (g : C(P', P)) :
    (F.pull g).total = Prod.map id g ⁻¹' F.total := by
  simp only [total, pull, preimage_iUnion]

theorem ParamFamily.paramTangent_total_pull (F : ParamFamily n n m k P) (g : C(P', P))
    (p : Canon.Bordism.Ambient n × P') :
    paramTangent (F.pull g).total p = paramTangent F.total (p.1, g p.2) := by
  rw [F.total_pull]
  rfl

namespace FramedParamFamily

/-- The value of the framing at a point of a member. -/
def vecAt (F : FramedParamFamily n m k P) {p : Canon.Bordism.Ambient n × P} (hp : p ∈ F.1.total) :
    Fin n → Canon.Bordism.Ambient n :=
  F.2.vec ⟨p, hp⟩

/-- Framed tuples with the same families and the same vectors are equal. -/
theorem ext' {F G : FramedParamFamily n m k P} (h : F.1 = G.1)
    (hv : ∀ p (hp : p ∈ F.1.total) (hp' : p ∈ G.1.total), F.vecAt hp = G.vecAt hp') : F = G := by
  obtain ⟨F, φ⟩ := F
  obtain ⟨G, ψ⟩ := G
  obtain rfl : F = G := h
  exact congrArg (Sigma.mk F) (ParamFraming.ext (funext fun p ↦ hv p.1 p.2 p.2))

theorem mem_total_of_mem_pull {F : ParamFamily n n m k P} {g : C(P', P)}
    {p : Canon.Bordism.Ambient n × P'} (hp : p ∈ (F.pull g).total) : (p.1, g p.2) ∈ F.total := by
  rw [F.total_pull] at hp
  exact hp

/-- The pullback of a framed tuple along a continuous map of parameters. -/
def pull (F : FramedParamFamily n m k P) (g : C(P', P)) : FramedParamFamily n m k P' :=
  ⟨F.1.pull g,
    { vec := fun p ↦ F.2.vec ⟨_, mem_total_of_mem_pull p.2⟩
      continuous_vec := F.2.continuous_vec.comp
          (((continuous_fst.comp continuous_subtype_val).prodMk
        (g.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      linearIndependent := fun _ ↦ F.2.linearIndependent _
      span_eq := fun p ↦
        (F.2.span_eq _).trans (F.1.paramTangent_total_pull g p.1).symm }⟩

theorem pull_pull (F : FramedParamFamily n m k P) (g : C(P', P)) (g' : C(P'', P')) :
    (F.pull g).pull g' = F.pull (g.comp g') :=
  ext' rfl fun _ _ _ ↦ rfl

/-- Two framed tuples have the same framed member over a pair of parameters. -/
def SameMember (F : FramedParamFamily n m k P) (s : P) (G : FramedParamFamily n m k P')
    (s' : P') : Prop :=
  F.1.SameMember s G.1 s' ∧
    ∀ e (he : (e, s) ∈ F.1.total) (he' : (e, s') ∈ G.1.total), F.vecAt he = G.vecAt he'

/-- Framed tuples with the same members are equal. -/
theorem eq_of_sameMember {F G : FramedParamFamily n m k P} (h : ∀ s, F.SameMember s G s) :
    F = G :=
  ext' (ParamFamily.eq_of_sameMember fun s ↦ (h s).1) fun p hp hp' ↦ (h p.2).2 p.1 hp hp'

variable {ι : Type*} [Finite ι] {C : ι → Set P'}

/-- Framed tuples given on the members of a finite closed cover, with the same framed members on
overlaps, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (F : ∀ j, FramedParamFamily n m k (C j))
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (F j).SameMember ⟨x, h⟩ (F j') ⟨x, h'⟩) :
    ∃ G : FramedParamFamily n m k P', ∀ j (x : C j), G.SameMember x (F j) x := by
  obtain ⟨G, hG⟩ := ParamFamily.exists_glue hC hcov (fun j ↦ (F j).1)
    fun j j' x h h' ↦ (hagree j j' x h h').1
  choose sel hsel using hcov
  have hmem : ∀ p : G.total, (p.1.1, (⟨p.1.2, hsel p.1.2⟩ : C (sel p.1.2))) ∈
      (F (sel p.1.2)).1.total := fun p ↦
    ((hG _ ⟨p.1.2, hsel p.1.2⟩).mem_total_iff p.1.1).1 p.2
  let v : G.total → Fin n → Canon.Bordism.Ambient n := fun p ↦
    (F (sel p.1.2)).vecAt (hmem p)
  have hval : ∀ j (x : C j) e (he : (e, x.1) ∈ G.total) (he' : (e, x) ∈ (F j).1.total),
      v ⟨_, he⟩ = (F j).vecAt he' := fun j x e he he' ↦
    (hagree _ j x.1 (hsel x.1) x.2).2 e (hmem ⟨_, he⟩) he'
  have hcont : Continuous v := by
    refine (locallyFinite_of_finite fun j ↦ {p | (p : G.total).1.2 ∈ C j}).continuous
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨sel p.1.2, hsel p.1.2⟩)
      (fun j ↦ (hC j).preimage (continuous_snd.comp continuous_subtype_val))
      fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    have hm : ∀ x : {p | (p : G.total).1.2 ∈ C j},
        (x.1.1.1, (⟨x.1.1.2, x.2⟩ : C j)) ∈ (F j).1.total := fun x ↦
      ((hG j ⟨_, x.2⟩).mem_total_iff x.1.1.1).1 x.1.2
    have hmap : Continuous fun x : {p | (p : G.total).1.2 ∈ C j} ↦
        (⟨_, hm x⟩ : (F j).1.total) :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk _)).subtype_mk _
    exact ((F j).2.continuous_vec.comp hmap).congr fun x ↦
      (hval j ⟨x.1.1.2, x.2⟩ x.1.1.1 x.1.2 (hm x)).symm
  refine ⟨⟨G, ⟨v, hcont, fun p ↦ (F _).2.linearIndependent _, fun p ↦ ?_⟩⟩,
    fun j x ↦ ⟨hG j x, fun e he he' ↦ hval j x e he he'⟩⟩
  refine ((F _).2.span_eq _).trans ?_
  unfold paramTangent
  simp only [(hG _ ⟨p.1.2, hsel p.1.2⟩).mem_total_iff]

/-- Framed tuples over topological simplices are the simplices of the space of framed
bordisms. -/
noncomputable def topologicalEquiv {a : SimplexCategory} :
    FramedParamFamily n m k (TopologicalSimplex a.len) ≃
      StructuredFamily (framingStructure n) m k a where
  toFun F :=
    ⟨{ intervals := F.1.grid.toIntervalGrid
       part := F.1.part
       isBordismFamily := fun β ↦
        let h := (ParamFamily.topologicalEquiv F.1).isBordismFamily β
        { mem_box := h.mem_box
          exists_chart := h.exists_chart
          isClosed := h.isClosed
          proper := h.proper
          bounded := h.bounded
          submersive := h.submersive }
       disjoint := F.1.disjoint },
      ({ vec := F.2.vec
         continuous_vec := F.2.continuous_vec
         linearIndependent := F.2.linearIndependent
         span_eq := F.2.span_eq } : Framing _)⟩
  invFun σ :=
    ⟨ParamFamily.topologicalEquiv.symm σ.family.toOfDim,
      { vec := (σ.str : Framing _).vec
        continuous_vec := (σ.str : Framing _).continuous_vec
        linearIndependent := (σ.str : Framing _).linearIndependent
        span_eq := (σ.str : Framing _).span_eq }⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The change of parameters along a map of simplices is the pullback. -/
theorem topologicalEquiv_pull {a b : SimplexCategory}
    (F : FramedParamFamily n m k (TopologicalSimplex b.len)) (f : a ⟶ b) :
    topologicalEquiv (F.pull (TopologicalSimplex.map f)) =
      (topologicalEquiv F).reindex some (fun _ ↦ OrderHom.id) f := by
  refine topologicalEquiv.symm.injective ?_
  rw [Equiv.symm_apply_apply]
  refine ext' ?_ fun _ _ _ ↦ rfl
  exact ParamFamily.topologicalEquiv.injective <|
    (ParamFamily.topologicalEquiv_pull F.1 f).trans
      (BordismFamilyOfDim.ext rfl rfl)

end FramedParamFamily

end HigherBord
