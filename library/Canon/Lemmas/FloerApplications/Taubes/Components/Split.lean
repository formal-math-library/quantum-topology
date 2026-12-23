/-
Families of curves in two parts: their sections, forms, normal operators and framed ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Product.Borders
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv

/-!
# Curves in two parts

A family of curves is split into two families.  Sections and forms along it are pairs, and the
deformed normal operator is the product of those of the two parts.  A border along some of the
curves is a border along all of them, and so are the framings of the ends.

## Main definitions

* `FarFloer.Taubes.splitPi`: a family of vectors as a pair of families.
* `FarFloer.Taubes.extendBorder`: a border along some of the curves, as one along all.
* `FarFloer.Taubes.liftPoint`: a point of one of the curves, as one of all.
* `FarFloer.Taubes.splitEquiv`: pairs of sections along the two parts, as sections along all.

## Main results

* `FarFloer.Taubes.splitEquiv_normalOperator`: the normal operator of the curves.
* `FarFloer.Taubes.splitEquiv_push`: products of borders along the two parts.
* `FarFloer.Taubes.withEnds_extendBorder`: framings of ends of some of the curves.
-/

open scoped Manifold ContDiff Topology
open Set EmbeddedContact SingularInstanton FarFloer.Signs FarTopology.InstantonClosed

noncomputable section

namespace FarFloer.Taubes

section

variable {ι ι' : Type*} {i : ι' → ι} {V : ι → Type*} [∀ k, Zero (V k)]

open Classical in
/-- A family of vectors, extended by zero along the map `i` of the indices. -/
def extendPi (f : (l : ι') → V (i l)) (k : ι) : V k :=
  if h : ∃ l, i l = k then h.choose_spec ▸ f h.choose else 0

/-- Along an injective map the extended family has the given values. -/
theorem extendPi_apply (hi : Function.Injective i) (f : (l : ι') → V (i l)) (l : ι') :
    extendPi f (i l) = f l := by
  have h : ∃ l', i l' = i l := ⟨l, rfl⟩
  rw [extendPi, dif_pos h]
  have key : ∀ (l' : ι') (h' : i l' = i l), h' ▸ f l' = f l := fun l' h' => by
    obtain rfl := hi h'
    rfl
  exact key _ h.choose_spec

/-- Elsewhere it is zero. -/
theorem extendPi_of_ne (f : (l : ι') → V (i l)) {k : ι} (h : ∀ l, i l ≠ k) : extendPi f k = 0 :=
  dif_neg fun ⟨l, hl⟩ => h l hl

/-- A vector at one place is extended from that place. -/
theorem extendPi_update [DecidableEq ι] [DecidableEq ι'] (hi : Function.Injective i) (l : ι')
    (v : V (i l)) : extendPi (i := i) (Function.update (0 : (l : ι') → V (i l)) l v) =
      Function.update (0 : (k : ι) → V k) (i l) v := by
  funext k
  by_cases hk : ∃ l', i l' = k
  · obtain ⟨l', rfl⟩ := hk
    rw [extendPi_apply hi]
    by_cases h : l' = l
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (hi h')]
      rfl
  · rw [extendPi_of_ne _ fun l' hl' => hk ⟨l', hl'⟩, Function.update_of_ne fun h => hk ⟨l, h.symm⟩]
    rfl

end

/-- Two families over the two parts are one family. -/
theorem exists_family {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) {V : ι → Type*}
    (a : (k : ι₁) → V (e (.inl k))) (b : (k : ι₂) → V (e (.inr k))) :
    ∃ f : (k : ι) → V k, (fun k => f (e (.inl k))) = a ∧ (fun k => f (e (.inr k))) = b :=
  ⟨Equiv.piCongrLeft V e fun k => Sum.rec a b k,
    funext fun k => Equiv.piCongrLeft_apply_apply V e _ (.inl k),
    funext fun k => Equiv.piCongrLeft_apply_apply V e _ (.inr k)⟩

section

variable {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (V : ι → Type*) [∀ k, AddCommGroup (V k)]
  [∀ k, Module ℝ (V k)]

/-- A family of vectors over `ι`, as a pair of families over the two parts. -/
def splitPi : ((k : ι) → V k) ≃ₗ[ℝ] ((k : ι₁) → V (e (.inl k))) × ((k : ι₂) → V (e (.inr k))) :=
  LinearEquiv.ofBijective
    { toFun := fun η => (fun k => η (e (.inl k)), fun k => η (e (.inr k)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } <| by
    refine ⟨fun η η' h => funext fun k => ?_, fun x => ?_⟩
    · obtain ⟨k | k, rfl⟩ := e.surjective k
      exacts [congrFun (congrArg Prod.fst h :) k, congrFun (congrArg Prod.snd h :) k]
    · obtain ⟨η, h₁, h₂⟩ := exists_family e x.1 x.2
      exact ⟨η, Prod.ext h₁ h₂⟩

variable {V}

/-- The families of the first part. -/
theorem splitPi_symm_inl (f : (k : ι₁) → V (e (.inl k))) :
    (splitPi e V).symm (f, 0) = extendPi (i := fun k => e (.inl k)) f := by
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact (extendPi_apply (e.injective.comp Sum.inl_injective) f k).symm
  · exact (extendPi_of_ne f fun l h => Sum.inl_ne_inr (e.injective h)).symm

/-- The families of the second part. -/
theorem splitPi_symm_inr (f : (k : ι₂) → V (e (.inr k))) :
    (splitPi e V).symm (0, f) = extendPi (i := fun k => e (.inr k)) f := by
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact (extendPi_of_ne f fun l h => Sum.inr_ne_inl (e.injective h)).symm
  · exact (extendPi_apply (e.injective.comp Sum.inr_injective) f k).symm

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

section

variable {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (u : ι → Parametrisation M)

/-- Sections along the curves, as pairs of sections along the two parts. -/
abbrev splitSection : SectionAlong u ≃ₗ[ℝ]
    SectionAlong (fun k => u (e (.inl k))) × SectionAlong (fun k => u (e (.inr k))) :=
  splitPi e fun k => (u k).Domain → ℝ × Space

/-- Forms along the curves, as pairs of forms along the two parts. -/
abbrev splitForm : FormAlong u ≃ₗ[ℝ]
    FormAlong (fun k => u (e (.inl k))) × FormAlong (fun k => u (e (.inr k))) :=
  splitPi e fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space

/-- The deformed normal operator acts on the two parts. -/
theorem splitForm_normalOperator (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u) :
    splitForm e u (normalOperator α J u b η) =
      Prod.map (normalOperator α J (fun k => u (e (.inl k))) fun k => b (e (.inl k)))
        (normalOperator α J (fun k => u (e (.inr k))) fun k => b (e (.inr k)))
        (splitSection e u η) :=
  rfl

/-- The admitted sections are the pairs of admitted sections. -/
theorem splitSection_mem_iff (η : SectionAlong u) :
    splitSection e u η ∈ normalSections α J (fun k => u (e (.inl k))) ×ˢ
      normalSections α J (fun k => u (e (.inr k))) ↔ η ∈ normalSections α J u := by
  refine ⟨fun h k => ?_, fun h => ⟨fun k => h (e (.inl k)), fun k => h (e (.inr k))⟩⟩
  obtain ⟨k | k, rfl⟩ := e.surjective k
  exacts [h.1 k, h.2 k]

/-- The admitted right-hand sides are the pairs of admitted ones. -/
theorem splitForm_mem_iff (f : FormAlong u) :
    splitForm e u f ∈ normalTargets α J (fun k => u (e (.inl k))) ×ˢ
      normalTargets α J (fun k => u (e (.inr k))) ↔ f ∈ normalTargets α J u := by
  refine ⟨fun h k => ?_, fun h => ⟨fun k => h (e (.inl k)), fun k => h (e (.inr k))⟩⟩
  obtain ⟨k | k, rfl⟩ := e.surjective k
  exacts [h.1 k, h.2 k]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The admitted forms on sections read one of the two parts. -/
theorem mem_normalForms_iff (l : SectionAlong u → ℝ) :
    l ∈ normalForms u ↔ ∃ q ∈ productForms (normalForms fun k => u (e (.inl k)))
      (normalForms fun k => u (e (.inr k))), l = fun η => q (splitSection e u η) := by
  constructor
  · rintro ⟨k, z, hz, w, rfl⟩
    obtain ⟨k | k, rfl⟩ := e.surjective k
    · exact ⟨_, Or.inl ⟨_, ⟨k, z, hz, w, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨_, ⟨k, z, hz, w, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨k, z, hz, w, rfl⟩, rfl⟩ | ⟨_, ⟨k, z, hz, w, rfl⟩, rfl⟩, rfl⟩
    exacts [⟨_, z, hz, w, rfl⟩, ⟨_, z, hz, w, rfl⟩]

end

section

variable {ι ι' : Type*} (i : ι' → ι) {u : ι → Parametrisation M}

/-- A form along some of the curves, extended by zero to all of them. -/
abbrev extendForm (f : FormAlong fun l => u (i l)) : FormAlong u :=
  extendPi (i := i) (V := fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) f

variable {i} in
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Along the given curves the extended form is the given one. -/
theorem extendForm_apply (hi : Function.Injective i) (f : FormAlong fun l => u (i l)) (l : ι') :
    extendForm i f (i l) = f l :=
  extendPi_apply (V := fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) hi f l

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Along the other curves it is zero. -/
theorem extendForm_of_ne (f : FormAlong fun l => u (i l)) {k : ι} (h : ∀ l, i l ≠ k) :
    extendForm i f k = 0 :=
  extendPi_of_ne (V := fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) f h

/-- A border along some of the curves, as a border along all of them. -/
def extendBorder (b : Border (SectionAlong fun l => u (i l)) (FormAlong fun l => u (i l))) :
    Border (SectionAlong u) (FormAlong u) :=
  carryBorder (extendForm i) (fun η l => η (i l)) b

/-- A point of one of the curves, as a point of all of them. -/
def liftPoint (x : Σ l, (u (i l)).Domain) : Σ k, (u k).Domain :=
  ⟨i x.1, x.2⟩

variable {i} (hi : Function.Injective i) (d : OrientationData α J) (lab : EndLabels u)

include hi

/-- The framing of an end of one of the curves. -/
theorem endBorder_extendBorder (x : Σ l, (u (i l)).Domain) (shift : ℝ) :
    lab.endBorder d (liftPoint i x) shift =
      extendBorder i (EndLabels.endBorder d (fun l => lab (i l)) x shift) := by
  classical
  have h : ∀ f, lab.carryTarget d ⟨i x.1, x.2⟩ shift f =
      extendForm i (EndLabels.carryTarget d (fun l => lab (i l)) x shift f) := fun f =>
    (extendPi_update hi x.1 _).symm
  show (⟨_, _, fun j => lab.carryTarget d ⟨i x.1, x.2⟩ shift _, _, _⟩ :
    Border (SectionAlong u) (FormAlong u)) = _
  rw [funext fun j => h _]
  rfl

/-- A border along some of the curves, followed by framings of their ends. -/
theorem withEnds_extendBorder
    (b : Border (SectionAlong fun l => u (i l)) (FormAlong fun l => u (i l)))
    (L : List (Σ l, (u (i l)).Domain)) (shift : ℝ) :
    lab.withEnds d (extendBorder i b) (L.map (liftPoint i)) shift =
      extendBorder i (EndLabels.withEnds d (fun l => lab (i l)) b L shift) := by
  induction L generalizing b with
  | nil => rfl
  | cons x L ih =>
    rw [EndLabels.withEnds, List.map_cons, List.foldl_cons, endBorder_extendBorder hi d lab x shift]
    have h := ih (b.append (EndLabels.endBorder d (fun l => lab (i l)) x shift))
    rw [extendBorder, carryBorder_append] at h
    exact h

end

section

variable {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (u : ι → Parametrisation M)

variable (α J) in
/-- Pairs of admitted sections, right-hand sides and forms of the two parts correspond to those of
all the curves. -/
def splitEquiv : BorderEquiv
    (normalSections α J (fun k => u (e (.inl k))) ×ˢ normalSections α J fun k => u (e (.inr k)))
    (normalTargets α J (fun k => u (e (.inl k))) ×ˢ normalTargets α J fun k => u (e (.inr k)))
    (productForms (normalForms fun k => u (e (.inl k))) (normalForms fun k => u (e (.inr k))))
    (normalSections α J u) (normalTargets α J u) (normalForms u) where
  unknown := (splitSection e u).symm
  rhs := (splitForm e u).symm
  mem_unknown x := by rw [← splitSection_mem_iff e, LinearEquiv.apply_symm_apply]
  mem_rhs x := by rw [← splitForm_mem_iff e, LinearEquiv.apply_symm_apply]
  mem_form q := by
    refine ⟨fun h => ?_, fun h => (mem_normalForms_iff e u _).2 ⟨q, h, rfl⟩⟩
    obtain ⟨q', hq', h⟩ := (mem_normalForms_iff e u _).1 h
    obtain rfl : q = q' := funext fun x => by
      simpa using congrFun h ((splitSection e u).symm x)
    exact hq'

/-- They intertwine the deformed normal operators. -/
theorem splitEquiv_normalOperator (b : (k : ι) → (u k).Domain → ℝ)
    (x : SectionAlong (fun k => u (e (.inl k))) × SectionAlong fun k => u (e (.inr k))) :
    normalOperator α J u b ((splitEquiv α J e u).unknown x) = (splitEquiv α J e u).rhs
      (Prod.map (normalOperator α J (fun k => u (e (.inl k))) fun k => b (e (.inl k)))
        (normalOperator α J (fun k => u (e (.inr k))) fun k => b (e (.inr k))) x) := by
  show _ = (splitForm e u).symm _
  rw [LinearEquiv.eq_symm_apply, splitForm_normalOperator]
  exact congrArg _ ((splitSection e u).apply_symm_apply x)

/-- The product of two borders, carried to all the curves, is the first followed by the second. -/
theorem splitEquiv_push
    (b : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k))))
    (b' : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k)))) :
    (splitEquiv α J e u).push (productBorder b b') =
      (extendBorder (fun k => e (.inl k)) b).append (extendBorder (fun k => e (.inr k)) b') := by
  have h1 : carryBorder (splitForm e u).symm (splitSection e u)
      (carryBorder (LinearMap.inl ℝ _ _) Prod.fst b) = extendBorder (fun k => e (.inl k)) b :=
    congrArg (fun j => carryBorder j (fun (η : SectionAlong u) k => η (e (.inl k))) b)
      (funext (splitPi_symm_inl (V := fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) e))
  have h2 : carryBorder (splitForm e u).symm (splitSection e u)
      (carryBorder (LinearMap.inr ℝ _ _) Prod.snd b') = extendBorder (fun k => e (.inr k)) b' :=
    congrArg (fun j => carryBorder j (fun (η : SectionAlong u) k => η (e (.inr k))) b')
      (funext (splitPi_symm_inr (V := fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) e))
  rw [← h1, ← h2, ← carryBorder_append]
  rfl

end

end FarFloer.Taubes

end
