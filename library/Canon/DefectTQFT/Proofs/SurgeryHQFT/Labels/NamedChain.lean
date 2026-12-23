/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Chains
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Named
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cone

/-!
# Chains of labelled complexes realised by triangulations

A chain of oriented complexes with degrees that starts at the completion of a triangulation of a
space is a chain of triangulations of that space: a move gives the exchanged triangulation,
the same at the common points, a gauge keeps it and a renaming renames its vertices.
The triangulation stays the same at the points of the faces below the apex.

## Main definitions

* `DefectTQFT.NamedTriangulation.rename`: renamed vertices.
* `DefectTQFT.apexFaces`: the faces below the apex.
* `DefectTQFT.NamedStep`: the three changes, with their triangulations.

## Main results

* `DefectTQFT.exists_namedChain`: chains are realised.
* `DefectTQFT.NamedTriangulation.exists_homeomorph_of_faces_eq`: the end is fixed up to a
  homeomorphism of the space.
-/

open Set Function
open DefectTQFT.Away

noncomputable section

namespace DefectTQFT

variable {W : Type*} [TopologicalSpace W] {V : Type*}

namespace NamedTriangulation

/-- The triangulation with renamed vertices. -/
def rename (p : NamedTriangulation W V) (π : Equiv.Perm V) : NamedTriangulation W V :=
  ⟨p.T, p.name.trans π.toEmbedding⟩

theorem coord_rename (p : NamedTriangulation W V) (π : Equiv.Perm V)
    (z : p.T.complex.stdRealization) : (p.rename π).coord z = p.coord z ∘ π.symm := by
  funext v
  by_cases h : ∃ i, p.name i = π.symm v
  · obtain ⟨i, hi⟩ := h
    obtain rfl : π (p.name i) = v := by rw [hi, π.apply_symm_apply]
    exact ((p.rename π).coord_name z i).trans
      ((congrArg (p.coord z) (π.symm_apply_apply _)).trans (p.coord_name z i)).symm
  · refine (Function.extend_apply' (f := (p.rename π).name) _ _ v ?_).trans
      (Function.extend_apply' (f := p.name) (z : Fin p.T.numVertices → ℝ) (0 : V → ℝ) (π.symm v)
        h).symm
    rintro ⟨i, hi⟩
    exact h ⟨i, (π.symm_apply_eq.2 hi.symm).symm⟩

variable [DecidableEq V]

theorem faces_rename (p : NamedTriangulation W V) (π : Equiv.Perm V) :
    (p.rename π).faces = Pachner.rename π p.faces :=
  (Pachner.rename_rename p.name π _).symm

/-- Triangulations with the same named complex differ by a homeomorphism of the space. -/
theorem exists_homeomorph_of_faces_eq [T2Space W] (p q : NamedTriangulation W V)
    (h : p.faces = q.faces) :
    ∃ e : W ≃ₜ W,
      ∀ z z', p.coord z = q.coord z' → e (p.T.toHomeomorph z) = q.T.toHomeomorph z' := by
  choose f hf using fun z => q.exists_coord_eq (h ▸ p.inFaces_coord z)
  choose g hg using fun z => p.exists_coord_eq (h ▸ q.inFaces_coord z)
  have hfc : Continuous f :=
    ((q.continuous_coord.isClosedEmbedding q.coord_injective).isEmbedding.continuous_iff).2 <| by
      simpa only [comp_def, hf] using p.continuous_coord
  let e : p.T.complex.stdRealization ≃ₜ q.T.complex.stdRealization :=
    hfc.homeoOfEquivCompactToT2 (f :=
      { toFun := f
        invFun := g
        left_inv := fun z => p.coord_injective ((hg _).trans (hf z))
        right_inv := fun z => q.coord_injective ((hf _).trans (hg z)) })
  refine ⟨p.T.toHomeomorph.symm.trans (e.trans q.T.toHomeomorph), fun z z' hz => ?_⟩
  show q.T.toHomeomorph (f (p.T.toHomeomorph.symm (p.T.toHomeomorph z))) = _
  rw [Homeomorph.symm_apply_apply, q.coord_injective ((hf z).trans hz)]

end NamedTriangulation

variable [DecidableEq V] {G : Type*} [Group G] {n : ℕ}

/-- The faces that span one with the apex. -/
def apexFaces (X : Set (Finset (Option V))) : Set (Finset V) :=
  {t | insert none (t.image some) ∈ X}

variable (W V G n) in
/-- A named triangulation together with an oriented complex with degrees. -/
abbrev NamedState : Type _ :=
  NamedTriangulation W V × LabelState (Option V) G n

/-- A change of a triangulation with an oriented completion and flat degrees: a move that keeps
the degrees, realised by the exchange, a gauge, or a renaming that fixes the vertices below the
apex. -/
def NamedStep (a b : NamedState W V G n) : Prop :=
  a.1.faces = base a.2.1 ∧ b.1.faces = base b.2.1 ∧
    IsFlatOff none a.2.1 a.2.2.2 ∧ IsFlatOff none b.2.1 b.2.2.2 ∧
    apexFaces b.2.1 = apexFaces a.2.1 ∧
      ((SignedMove none n (a.2.1, a.2.2.1) (b.2.1, b.2.2.1) ∧
          AgreeEdges none a.2.1 b.2.1 a.2.2.2 b.2.2.2 ∧ ∃ A Q : Finset V,
            Pachner.IsAdmissible (some (n + 1)) a.1.faces A Q ∧
            b.2.1 = Pachner.exchange a.2.1 (A.image some) (Q.image some) ∧
              Agree (A.image some) (Q.image some) a.2.2.1 b.2.2.1 ∧
              a.1.IsExchangeOf b.1 A Q) ∨
        (b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ b.2.2.1 = a.2.2.1 ∧
          GaugeEquiv none a.2.1 a.2.2.2 b.2.2.2) ∨
        ∃ π : Equiv.Perm V, (∀ x, {none, some x} ∈ a.2.1 → π x = x) ∧ b.1 = a.1.rename π ∧
          b.2.1 = Pachner.rename π.optionCongr a.2.1 ∧
          b.2.2.1 = pushCycle π.optionCongr a.2.2.1 ∧
          b.2.2.2 = pullDeg π.optionCongr.symm a.2.2.2)

variable [T2Space W]

open Classical in
/-- **Chains are realised.** A chain of oriented complexes with degrees from the completion of a
triangulation is a chain of triangulations; the faces below the apex stay, with their points. -/
theorem exists_namedChain {s t : LabelState (Option V) G n}
    (h : LabelledChain none s t) (hfin : Pachner.IsFiniteComplex s.1)
    {p : NamedTriangulation W V} (hp : p.faces = base s.1) :
    ∃ q : NamedTriangulation W V, q.faces = base t.1 ∧
      Relation.ReflTransGen NamedStep ((p, s) : NamedState W V G n) (q, t) ∧
      Pachner.IsFiniteComplex t.1 ∧ apexFaces t.1 = apexFaces s.1 ∧
      ∀ z, InFaces (apexFaces s.1) (p.coord z) →
        ∃ z', q.coord z' = p.coord z ∧ q.T.toHomeomorph z' = p.T.toHomeomorph z := by
  induction h with
  | refl => exact ⟨p, hp, .refl, hfin, rfl, fun z _ => ⟨z, rfl, rfl⟩⟩
  | @tail u v _ hstep ih =>
    obtain ⟨q, hq, hch, hu, hapex, hfix⟩ := ih
    obtain ⟨hflat, hflat', hkind⟩ := hstep
    rcases hkind with ⟨hmove, hag⟩ | ⟨h₁, h₂, hg⟩ | ⟨π, hπo, hπ, h₁, h₂, h₃⟩
    · obtain ⟨hK, -, -, A', Q', hAQ, hadm, hoA, hoQ, he, hagree⟩ := id hmove
      obtain ⟨A, Q, rfl, rfl, hb, hadm₀, -, -, hbe⟩ :=
        exists_base_exchange (B := apexFaces u.1) hu hAQ hadm hoA hoQ fun _ => Iff.rfl
      obtain ⟨r, hex⟩ := q.exists_exchange (A := A) (Q := Q) (hq ▸ hb)
      have hr := hex.faces_eq
      have hv : r.faces = base v.1 := by
        rw [hr, hq, show v.1 = _ from he]
        exact hbe.symm
      have hmv : Move none (n + 1) u.1 v.1 := ⟨hK, _, _, hAQ, hadm, hoA, hoQ, he⟩
      have hvfin := hmv.isFiniteComplex
      have hapx : apexFaces v.1 = apexFaces u.1 :=
        Set.ext fun a => hmv.mem_iff_of_apex_mem (Finset.mem_insert_self _ _)
      refine ⟨r, hv, hch.tail
        ⟨hq, hv, hflat, hflat', hapx, Or.inl ⟨hmove, hag, A, Q, hq ▸ hadm₀, he, hagree,
          hex⟩⟩, hvfin,
        hapx.trans hapex, fun z hz => ?_⟩
      obtain ⟨w, hw, hwT⟩ := hfix z hz
      obtain ⟨a, ha, h0, hsupp, hsum⟩ := hz
      have har : a ∈ r.faces := by
        rw [hv]
        refine hvfin.mem_of_subset (s := insert none (a.image some)) ?_ (Finset.subset_insert _ _)
        show a ∈ apexFaces v.1
        rwa [hapx, hapex]
      obtain ⟨z', hz'⟩ := r.exists_coord_eq (x := p.coord z) ⟨a, har, h0, hsupp, hsum⟩
      exact ⟨z', hz', (hex.coincide w z' (hw.trans hz'.symm)).symm.trans hwT⟩
    · refine ⟨q, hq.trans (congrArg base h₁).symm, hch.tail ⟨hq, hq.trans (congrArg base h₁).symm,
        hflat, hflat', congrArg apexFaces h₁, Or.inr (Or.inl ⟨rfl, h₁, h₂, hg⟩)⟩, h₁ ▸ hu,
        (congrArg apexFaces h₁).trans hapex, hfix⟩
    · obtain ⟨ρ, rfl⟩ : ∃ ρ : Equiv.Perm V, ρ.optionCongr = π := by
        refine ⟨Equiv.removeNone π, Equiv.ext fun x => ?_⟩
        cases x with
        | none => simpa using hπo.symm
        | some y =>
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1
            (fun e => Option.some_ne_none y (π.injective (e.trans hπo.symm)))
          exact (Equiv.removeNone_some π ⟨w, hw⟩)
      have hρ : ∀ x, {none, some x} ∈ u.1 → ρ x = x := fun x hx =>
        Option.some_injective V (hπ (some x) hx)
      have himg : ∀ a : Finset V, (a.image ρ).image some = (a.image some).image ρ.optionCongr :=
        fun a => by
          rw [Finset.image_image, Finset.image_image]
          rfl
      have hv : (q.rename ρ).faces = base v.1 := by
        rw [q.faces_rename, hq, h₁]
        ext a
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact ⟨b.image some, hb, (himg b).symm⟩
        · rintro ⟨b, hb, e⟩
          refine ⟨a.image ρ.symm, ?_, by simp [Finset.image_image]⟩
          have hb' : b = (a.image ρ.symm).image some := by
            apply Finset.image_injective ρ.optionCongr.injective
            rw [show b.image ρ.optionCongr = _ from e, ← himg]
            simp [Finset.image_image]
          show _ ∈ u.1
          exact hb' ▸ hb
      have hvfin : Pachner.IsFiniteComplex v.1 := h₁ ▸ hu.rename _
      have hfixed : ∀ a ∈ apexFaces u.1, ∀ x ∈ a, ρ x = x := fun a ha x hx =>
        hρ x (hu.mem_of_subset ha (Finset.insert_subset_insert _
          (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hx))))
      have hapx : apexFaces v.1 = apexFaces u.1 := by
        ext a
        show insert none (a.image some) ∈ v.1 ↔ insert none (a.image some) ∈ u.1
        rw [h₁]
        constructor
        · rintro ⟨b, hb, e⟩
          have e' : b.image ρ.optionCongr = insert none (a.image some) := e
          have hnone : none ∈ b := by
            obtain ⟨c, hc, hc'⟩ := Finset.mem_image.1 (e' ▸ Finset.mem_insert_self none _)
            rwa [← ρ.optionCongr.injective (hc'.trans (hπo.symm))]
          have hb' : b.image ρ.optionCongr = b := by
            refine (Finset.image_congr fun c hc => ?_).trans Finset.image_id
            cases c with
            | none => exact hπo
            | some y =>
              refine hπ _ (hu.mem_of_subset hb (Finset.insert_subset hnone
                (Finset.singleton_subset_iff.2 hc)))
          rwa [← e', hb']
        · intro ha
          refine ⟨_, ha, ?_⟩
          show (insert none (a.image some)).image ρ.optionCongr = _
          rw [Finset.image_insert, hπo, ← himg,
            (Finset.image_congr fun x hx => hfixed a ha x hx).trans Finset.image_id]
      refine ⟨q.rename ρ, hv, hch.tail ⟨hq, hv, hflat, hflat', hapx,
        Or.inr (Or.inr ⟨ρ, hρ, rfl, h₁, h₂, h₃⟩)⟩, hvfin, hapx.trans hapex, fun z hz => ?_⟩
      obtain ⟨w, hw, hwT⟩ := hfix z hz
      refine ⟨w, ?_, hwT⟩
      obtain ⟨a, ha, -, hsupp, -⟩ := hz
      rw [q.coord_rename, hw]
      funext x
      by_cases hx : ρ.symm x ∈ a
      · have := hfixed a (hapex ▸ ha) _ hx
        rw [ρ.apply_symm_apply] at this
        exact congrArg (p.coord z) this.symm
      · refine (hsupp _ hx).trans (hsupp _ fun hxa => hx ?_).symm
        rwa [show ρ.symm x = x from ρ.symm_apply_eq.2 (hfixed a (hapex ▸ ha) x hxa).symm]

end DefectTQFT

end
