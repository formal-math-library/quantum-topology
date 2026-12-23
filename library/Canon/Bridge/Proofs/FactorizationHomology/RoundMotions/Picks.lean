/-
Planes picked out of families, and the configurations of the three generators.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Pair

/-!
# Picking planes

The morphism that keeps chosen planes by the identity and forgets the others, and its composites
with the configurations of renumbering, pair and drop: planes picked after such a configuration
are picked planes, or picked planes followed by the configuration on one disc.

## Main definitions

* `FactorizationHomology.Bridge.pick`, `FactorizationHomology.Bridge.planeProj`.

## Main results

* `pick_comp`, `hom_ext_planeProj`, `spreadConfig_relabel_toHom`, `pair_comp_planeProj_zero`,
  `drop_comp_planeProj_zero`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n r : ℕ}

open Classical in
/-- What picking does with one plane. -/
def pickComponent (σ : Fin n → Fin m) (i : Fin m) :
    Fam.Component (planes.{u} m) (planes.{u} n) i :=
  if h : ∃ j, σ j = i then Sum.inr ⟨h.choose, 𝟙 _⟩ else Sum.inl PUnit.unit

theorem pickComponent_apply {σ : Fin n → Fin m} (hσ : Function.Injective σ) (j : Fin n) :
    pickComponent.{u} σ (σ j) = Sum.inr ⟨j, 𝟙 _⟩ := by
  have h : ∃ j', σ j' = σ j := ⟨j, rfl⟩
  rw [pickComponent, dif_pos h, hσ h.choose_spec]

theorem pickComponent_eq_inl {σ : Fin n → Fin m} {i : Fin m} (h : ∀ j, σ j ≠ i) :
    pickComponent.{u} σ i = Sum.inl PUnit.unit :=
  dif_neg fun ⟨j, hj⟩ => h j hj

theorem pickComponent_eq_inr {σ : Fin n → Fin m} {i : Fin m} {j : Fin n}
    {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : pickComponent.{u} σ i = Sum.inr ⟨j, f⟩) : σ j = i ∧ f = 𝟙 _ := by
  by_cases hi : ∃ j', σ j' = i
  · rw [pickComponent, dif_pos hi] at h
    obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨hi.choose_spec, (eq_of_heq hf).symm⟩
  · rw [pickComponent, dif_neg hi] at h
    exact (Sum.inl_ne_inr h).elim

theorem isHom_pick (σ : Fin n → Fin m) :
    Fam.IsHom (X := planes.{u} m) (Y := planes.{u} n) (pickComponent σ) := by
  refine ⟨fun i j f h => ?_, fun i i' j f f' hne h h' => ?_⟩
  · rw [(pickComponent_eq_inr h).2, (Surface.forget false).map_id]
    exact Function.injective_id
  · exact absurd ((pickComponent_eq_inr h).1.symm.trans (pickComponent_eq_inr h').1) hne

/-- The planes `σ 0, σ 1, …` kept by the identity, the others forgotten. -/
def pick (σ : Fin n → Fin m) : planes.{u} m ⟶ planes.{u} n :=
  ⟨pickComponent σ, isHom_pick σ⟩

/-- One plane kept. -/
abbrev planeProj (i : Fin m) : planes.{u} m ⟶ planes.{u} 1 :=
  pick fun _ => i

theorem component_comp_inr {f : planes.{u} l ⟶ planes.{u} m} {g : planes.{u} m ⟶ planes.{u} n}
    {i : Fin l} {j : Fin m} {k : Fin n} {a b : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (hf : f.1 i = Sum.inr ⟨j, a⟩) (hg : g.1 j = Sum.inr ⟨k, b⟩) :
    (f ≫ g).1 i = Sum.inr ⟨k, a ≫ b⟩ :=
  (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, a, b, hf, hg, rfl⟩

theorem component_comp_inl {f : planes.{u} l ⟶ planes.{u} m} {g : planes.{u} m ⟶ planes.{u} n}
    {i : Fin l} {j : Fin m} {a : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (hf : f.1 i = Sum.inr ⟨j, a⟩) (hg : g.1 j = Sum.inl PUnit.unit) :
    (f ≫ g).1 i = Sum.inl PUnit.unit := by
  refine (congrArg (fun c => Fam.compComponent c g.1) hf).trans ?_
  show Sum.map id _ (g.1 j) = _
  rw [hg]
  rfl

theorem component_inl_comp {f : planes.{u} l ⟶ planes.{u} m} (g : planes.{u} m ⟶ planes.{u} n)
    {i : Fin l} (hf : f.1 i = Sum.inl PUnit.unit) : (f ≫ g).1 i = Sum.inl PUnit.unit :=
  congrArg (fun c => Fam.compComponent c g.1) hf

/-- A morphism after picking is known on the picked planes. -/
theorem pick_comp_apply {σ : Fin m → Fin l} (hσ : Function.Injective σ)
    (g : planes.{u} m ⟶ planes.{u} n) (j : Fin m) : (pick σ ≫ g).1 (σ j) = g.1 j := by
  rcases h : g.1 j with c | ⟨k, b⟩
  · exact component_comp_inl (pickComponent_apply hσ j) h
  · exact (component_comp_inr (pickComponent_apply hσ j) h).trans
      (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp b))))

theorem pick_comp_apply_eq_inl {σ : Fin m → Fin l} (g : planes.{u} m ⟶ planes.{u} n) {i : Fin l}
    (h : ∀ j, σ j ≠ i) : (pick σ ≫ g).1 i = Sum.inl PUnit.unit :=
  component_inl_comp g (pickComponent_eq_inl h)

/-- Picking twice is picking. -/
theorem pick_comp (σ : Fin m → Fin l) (ρ : Fin n → Fin m) (hσ : Function.Injective σ)
    (hρ : Function.Injective ρ) : pick.{u} σ ≫ pick ρ = pick (σ ∘ ρ) := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases h : ∃ j, σ j = i
  · obtain ⟨j, rfl⟩ := h
    rw [pick_comp_apply hσ]
    by_cases h' : ∃ a, ρ a = j
    · obtain ⟨a, rfl⟩ := h'
      exact (pickComponent_apply hρ a).trans (pickComponent_apply (hσ.comp hρ) a).symm
    · push Not at h'
      exact (pickComponent_eq_inl h').trans
        (pickComponent_eq_inl (σ := σ ∘ ρ) fun a e => h' a (hσ e)).symm
  · push Not at h
    exact (pick_comp_apply_eq_inl _ h).trans
      (pickComponent_eq_inl (σ := σ ∘ ρ) fun a => h (ρ a)).symm

theorem pick_id : pick.{u} (id : Fin n → Fin n) = 𝟙 _ :=
  Subtype.ext (funext fun i => pickComponent_apply Function.injective_id i)

theorem planeProj_zero : planeProj.{u} (0 : Fin 1) = 𝟙 _ :=
  (congrArg pick (funext fun i => (Subsingleton.elim i 0).symm)).trans pick_id

/-- Morphisms of families of planes agree when they agree after every projection. -/
theorem hom_ext_planeProj
    {X : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)}
    {f g : X ⟶ planes.{u} n} (h : ∀ j, f ≫ planeProj j = g ≫ planeProj j) : f = g := by
  have key : ∀ (f g : X ⟶ planes.{u} n), (∀ j, f ≫ planeProj j = g ≫ planeProj j) →
      ∀ i j a, f.1 i = Sum.inr ⟨j, a⟩ → g.1 i = Sum.inr ⟨j, a⟩ := fun f g h i j a hf => by
    have hp := pickComponent_apply.{u} (σ := fun _ : Fin 1 => j)
      (Function.injective_of_subsingleton _) 0
    have e : (g ≫ planeProj j).1 i = Sum.inr ⟨(0 : Fin 1), a⟩ :=
      (congrArg (fun F : X ⟶ planes.{u} 1 => F.1 i) (h j)).symm.trans
        ((Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, a, 𝟙 _, hf, hp, Category.comp_id a⟩)
    obtain ⟨j', b, c, hg, hc, hbc⟩ := (Fam.compComponent_eq_inr_iff _ _ _ _).1 e
    obtain ⟨rfl, rfl⟩ := pickComponent_eq_inr hc
    exact hg.trans (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
      ((Category.comp_id b).symm.trans hbc))))
  refine Subtype.ext (funext fun i => ?_)
  rcases hf : f.1 i with c | ⟨j, a⟩
  · rcases hg : g.1 i with c' | ⟨j, a⟩
    · rfl
    · exact absurd ((key g f (fun j => (h j).symm) i j a hg).symm.trans hf) Sum.inr_ne_inl
  · exact (key f g h i j a hf).symm

/-- The component of an embedding of planes. -/
theorem toHom_apply (f : PlanesEmbedding m n) (i : Fin m) :
    f.toHom.{u}.1 i = Sum.inr ⟨f.index i,
      Surface.planeHom (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i)⟩ :=
  rfl

theorem planeHom_eq_id (f : PlanesEmbedding m n) {i : Fin m} (h : complexMap f i = id) :
    Surface.planeHom.{u} (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i) = 𝟙 _ := by
  have hf : f.map i = id := funext fun p => planeCoords.symm.injective
    (by simpa [complexMap] using congrFun h (planeCoords.symm p))
  exact (Surface.planeHom_congr hf _ _ _ contDiff_id Function.injective_id
    PlanesEmbedding.refl_positive).trans (Surface.planeHom_id _ _ _)

theorem complexMap_relabel (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    complexMap (spreadConfig (Canon.DiscConfiguration.relabel τ)) i = id := by
  rw [complexMap_spreadConfig]
  exact spreadMap_zero_one

/-- A renumbering picks. -/
theorem spreadConfig_relabel_toHom (τ : Equiv.Perm (Fin r)) :
    (spreadConfig (Canon.DiscConfiguration.relabel τ)).toHom.{u} = pick τ.symm := by
  refine Subtype.ext (funext fun i => ?_)
  rw [toHom_apply, planeHom_eq_id _ (complexMap_relabel τ i)]
  have h := pickComponent_apply.{u} τ.symm.injective (τ i)
  rw [τ.symm_apply_apply] at h
  exact h.symm

theorem toHom_comp_planeProj_of_ne (f : PlanesEmbedding m n) {i : Fin m} {j : Fin n}
    (h : f.index i ≠ j) : (f.toHom.{u} ≫ planeProj j).1 i = Sum.inl PUnit.unit :=
  component_comp_inl (toHom_apply f i) (pickComponent_eq_inl fun _ => h.symm)

theorem toHom_comp_planeProj_of_eq (f : PlanesEmbedding m n) {i : Fin m} {j : Fin n}
    (h : f.index i = j) : (f.toHom.{u} ≫ planeProj j).1 i = Sum.inr ⟨(0 : Fin 1),
      Surface.planeHom (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i)⟩ := by
  subst h
  exact (component_comp_inr (toHom_apply f i)
    (pickComponent_apply (σ := fun _ : Fin 1 => f.index i)
      (Function.injective_of_subsingleton _) 0)).trans
    (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.comp_id _))))

/-- A plane picked after an embedding that keeps only the plane `a` for it, by the identity. -/
theorem toHom_comp_planeProj (f : PlanesEmbedding m n) {a : Fin m} {j : Fin n}
    (ha : f.index a = j) (hid : complexMap f a = id) (h : ∀ i, i ≠ a → f.index i ≠ j) :
    f.toHom.{u} ≫ planeProj j = planeProj a := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : i = a
  · subst hi
    rw [toHom_comp_planeProj_of_eq f ha, planeHom_eq_id f hid]
    exact (pickComponent_apply (σ := fun _ : Fin 1 => i)
      (Function.injective_of_subsingleton _) 0).symm
  · rw [toHom_comp_planeProj_of_ne f (h i hi)]
    exact (pickComponent_eq_inl fun _ => Ne.symm hi).symm

theorem complexMap_pair_succ (i : Fin r) :
    complexMap (spreadConfig (Canon.DiscConfiguration.pair r)) i.succ.succ = id := by
  rw [complexMap_spreadConfig]
  exact spreadMap_zero_one

/-- The first two planes. -/
def firstTwo (r : ℕ) : Fin 2 → Fin (r + 2) :=
  ![0, 1]

theorem firstTwo_injective (r : ℕ) : Function.Injective (firstTwo r) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [firstTwo] at h ⊢

/-- A plane picked after an embedding is the embedding of the planes sent to it. -/
theorem toHom_comp_planeProj_eq_pick (f : PlanesEmbedding m n) {j : Fin n} (g : PlanesEmbedding r 1)
    {σ : Fin r → Fin m} (hσ : Function.Injective σ) (hj : ∀ i, f.index (σ i) = j)
    (h : ∀ i, (∀ a, σ a ≠ i) → f.index i ≠ j) (hmap : ∀ a, f.map (σ a) = g.map a) :
    f.toHom.{u} ≫ planeProj j = pick σ ≫ g.toHom := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : ∃ a, σ a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [toHom_comp_planeProj_of_eq f (hj a), pick_comp_apply hσ, toHom_apply,
      Surface.planeHom_congr (hmap a) _ _ _ (g.smooth a) (g.injective_map a) (g.det_pos a),
      Subsingleton.elim (α := Fin 1) (g.index a) 0]
  · push Not at hi
    rw [toHom_comp_planeProj_of_ne f (h i hi), pick_comp_apply_eq_inl _ hi]

/-- After two discs side by side in the first one, the first plane is that of the two. -/
theorem pair_comp_planeProj_zero (r : ℕ) :
    (spreadConfig (Canon.DiscConfiguration.pair r)).toHom.{u} ≫ planeProj 0 =
      pick (firstTwo r) ≫ (spreadConfig (Canon.DiscConfiguration.pair 0)).toHom := by
  refine toHom_comp_planeProj_eq_pick _ _ (firstTwo_injective r) (fun a => ?_) ?_ fun a => ?_
  · fin_cases a <;> rfl
  · exact Fin.cases (fun h => (h 0 rfl).elim) (Fin.cases (fun h => (h 1 rfl).elim)
      fun i _ => Fin.succ_ne_zero i)
  · fin_cases a <;> rfl

/-- After two discs side by side in the first one, the other planes are kept. -/
theorem pair_comp_planeProj_succ (j : Fin r) :
    (spreadConfig (Canon.DiscConfiguration.pair r)).toHom.{u} ≫ planeProj j.succ =
      planeProj j.succ.succ :=
  toHom_comp_planeProj _ rfl (complexMap_pair_succ j)
    (Fin.cases (fun _ => (Fin.succ_ne_zero j).symm) (Fin.cases (fun _ => (Fin.succ_ne_zero j).symm)
      fun _ hi e => hi (congrArg (fun a => a.succ) e)))

/-- After forgetting the first disc, the first plane is the empty one. -/
theorem drop_comp_planeProj_zero (r : ℕ) :
    (spreadConfig (Canon.DiscConfiguration.drop r)).toHom.{u} ≫ planeProj 0 =
      pick (Fin.elim0 : Fin 0 → Fin r) ≫
        (spreadConfig (Canon.DiscConfiguration.drop 0)).toHom :=
  toHom_comp_planeProj_eq_pick _ _ (fun a => a.elim0) (fun a => a.elim0)
    (fun i _ => Fin.succ_ne_zero i) fun a => a.elim0

/-- After forgetting the first disc, the other planes are kept. -/
theorem drop_comp_planeProj_succ (j : Fin r) :
    (spreadConfig (Canon.DiscConfiguration.drop r)).toHom.{u} ≫ planeProj j.succ =
      planeProj j := by
  refine toHom_comp_planeProj _ rfl ?_ fun _ hi e => hi (Fin.succ_injective _ e)
  rw [complexMap_spreadConfig]
  exact spreadMap_zero_one

end FactorizationHomology.Bridge

end
