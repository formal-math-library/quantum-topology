/-
The smoothings of a picture of crossings, compared in the category of cobordisms modulo the local
relations.
-/
import Canon.Lemmas.BarNatan.CubeKink
import Canon.Lemmas.BarNatan.DiskCob3.AddedDisc
import Canon.Lemmas.BarNatan.DiskCob3.FillEdge
import Canon.Lemmas.BarNatan.DiskCob3.OneCircle
import Canon.Lemmas.BarNatan.DiskCob3l.Sphere
import Canon.Lemmas.BarNatan.DiskCob3l.Window
import Canon.Lemmas.BarNatan.Proofs.CircleMerge

/-!
# Smoothings of pictures of crossings modulo the local relations

The curves of a smoothing of a picture of crossings can be followed from hole to hole in the wiring
diagram of the picture.  Three finite conditions on these walks are used to compare smoothings of
pictures and the saddles between them.

## Main definitions

* `BarNatan.ArcDiagram.SameEnds`: two smoothings have the same arcs.
* `BarNatan.ArcDiagram.SameSaddle`: two saddles are joined to the same points.
* `BarNatan.ArcDiagram.IsCircleState`: a smoothing has one circle, which runs through all crossings.
* `BarNatan.DiskCob3.IsTrace`: the isomorphisms of smoothings given by homeomorphisms of the disc.

## Main results

* `BarNatan.ArcPicture.exists_isTrace`: smoothings with the same arcs are isomorphic.
* `BarNatan.ArcPicture.stateCob_comp`: these isomorphisms commute with saddles.
* `BarNatan.ArcPicture.exists_cubeCircle`: a smoothing with one circle, in the cube of smoothings.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace ArcDiagram

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {k : ℕ}
  (W : ArcDiagram ι (fun _ => 4) k) (W' : ArcDiagram ι' (fun _ => 4) k) (m : ℕ)

/-- The curves of two smoothings join the same points of the outer circle, and there are no other
curves. -/
def SameEnds (t : ι → Bool) (t' : ι' → Bool) : Prop :=
  W.IsOpenState t m ∧ W'.IsOpenState t' m ∧
    ∀ q q' : Fin k, (W.fillStep (some ∘ t))^[m] (W.pair (Sum.inl q)) = Sum.inl q' →
      (W'.fillStep (some ∘ t'))^[m] (W'.pair (Sum.inl q)) = Sum.inl q'

instance (t : ι → Bool) (t' : ι' → Bool) : Decidable (W.SameEnds W' m t t') := by
  unfold SameEnds IsOpenState
  infer_instance

/-- There are no closed curves when all holes but `i` are filled. -/
def IsOpenAt (t : ι → Bool) (i : ι) : Prop :=
  ∀ x, isFreeEnd (fillOthers t i) ((W.fillStep (fillOthers t i))^[m] x) = true

instance (t : ι → Bool) (i : ι) : Decidable (W.IsOpenAt m t i) := by
  unfold IsOpenAt
  infer_instance

/-- The smoothings `t` and `s` differ at one crossing, and so do `t'` and `s'`, and the saddles
between them are joined to the same points of the outer circle. -/
def SameSaddle (t s : ι → Bool) (t' s' : ι' → Bool) : Prop :=
  ∃ (i : ι) (i' : ι') (r : Fin 4), (∀ j, j ≠ i → s j = t j) ∧ (∀ j, j ≠ i' → s' j = t' j) ∧
    t' i' = (t i != decide (r = 1 ∨ r = 3)) ∧ s' i' = (s i != decide (r = 1 ∨ r = 3)) ∧
    (∃ p, (W.fillEnds t i m (Sum.inr p)).isLeft) ∧
    (∀ u, W'.fillEnds t' i' m (Sum.map id (· + r) u) = Sum.map id (· + r) (W.fillEnds t i m u)) ∧
    W.IsOpenAt m t i ∧ W'.IsOpenAt m t' i'

instance (t s : ι → Bool) (t' s' : ι' → Bool) : Decidable (W.SameSaddle W' m t s t' s') := by
  unfold SameSaddle
  infer_instance

/-- The smoothing `t` has a closed curve.  There is no closed curve any more when one crossing is
changed, and the other curves still join the same points. -/
def IsCircleState (t : ι → Bool) : Prop :=
  (∃ (n : Fin m) (y : Σ _ : ι, Fin 4),
    (W.fillStep (some ∘ t))^[(n : ℕ) + 1] (Sum.inr y) = Sum.inr y) ∧
  ∀ i, W.IsOpenState (Function.update t i !t i) m ∧
    ∀ q, (W.fillStep (some ∘ t))^[m] (W.pair (Sum.inl q)) =
      (W.fillStep (some ∘ Function.update t i !t i))^[m] (W.pair (Sum.inl q))

instance (t : ι → Bool) : Decidable (W.IsCircleState m t) := by
  unfold IsCircleState IsOpenState
  infer_instance

end ArcDiagram

namespace DiskCob3

variable {B : Set ℂ} {S T U : DiskCob3 B}

/-- The morphism `f` of `Cob³/l` between two smoothings is given by a homeomorphism of the disc that
carries one smoothing to the other. -/
def IsTrace (f : (DiskCob3l.proj B).obj S ⟶ (DiskCob3l.proj B).obj T) : Prop :=
  ∃ (g : ℂ ≃ₜ ℂ) (h : Carries g S T), (DiskCob3l.proj B).map (traceIso h).hom = f

theorem IsTrace.comp {f : (DiskCob3l.proj B).obj S ⟶ (DiskCob3l.proj B).obj T}
    {f' : (DiskCob3l.proj B).obj T ⟶ (DiskCob3l.proj B).obj U} (h : IsTrace f) (h' : IsTrace f') :
    IsTrace (f ≫ f') := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨_, hg.trans hg', by rw [← traceIso_hom_comp_traceIso_hom, Functor.map_comp]⟩

theorem IsTrace.inv {i : (DiskCob3l.proj B).obj S ≅ (DiskCob3l.proj B).obj T} (h : IsTrace i.hom) :
    IsTrace i.inv := by
  obtain ⟨g, hg, hi⟩ := h
  have h1 : ∀ {f : ℂ ≃ₜ ℂ} (hf : Carries f S S), f = Homeomorph.refl ℂ →
      (traceIso hf).hom = 𝟙 S := by
    rintro _ hf rfl
    rw [traceIso_hom, move_refl]
  refine ⟨_, hg.symm, ?_⟩
  rw [← cancel_epi i.hom, Iso.hom_inv_id, ← hi, ← Functor.map_comp, traceIso_hom_comp_traceIso_hom,
    h1 _ g.self_trans_symm, CategoryTheory.Functor.map_id]

end DiskCob3

namespace ArcPicture

open DiskCob3

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {k : ℕ}
  {P : ArcPicture ι (fun _ => 4) k} {P' : ArcPicture ι' (fun _ => 4) k} (hP : P.IsCollared)
  (hP' : P'.IsCollared) {c : PlanarArcCode ι (fun _ => 4) k} {c' : PlanarArcCode ι' (fun _ => 4) k}
  (h : P.IsRecord c) (h' : P'.IsRecord c') (hl : c.toArcDiagram.loops = 0)
  (hl' : c'.toArcDiagram.loops = 0) {m m' : ℕ} {t s : ι → Bool} {t' s' : ι' → Bool}

include h hl

/-- If a smoothing of a picture of crossings has one circle, which runs through every crossing, then
the smoothings next to it are this smoothing without the circle. -/
theorem exists_cubeCircle [Nonempty ι] (hc : c.toArcDiagram.IsCircleState m t) :
    ∃ (S : DiskCob3 (circlePoints k)) (C : CubeCircle (fun s s' => (DiskCob3l.proj _).map
      (stateCob hP s s')) t ((DiskCob3l.proj _).obj S)),
        ∀ s hs, IsTrace (S := state hP s) (C.iso s hs).hom := by
  obtain ⟨⟨n, y, hy⟩, ho⟩ := hc
  choose S D g hD hS hg h₁ h₂ using fun i =>
    exists_addsDisc_state hP h hl (ho i).1 (ho i).2 hy
  let i₀ := Classical.arbitrary ι
  have key : ∀ s, IsCubeEdge t s ∨ IsCubeEdge s t → ∃ (g : ℂ ≃ₜ ℂ)
      (hg : DiskCob3.Carries g (S i₀) (state hP s)),
      (hD i₀).birth ≫ stateCob hP t s = (traceIso hg).hom ∧
        stateCob hP s t ≫ (hD i₀).death = (traceIso hg).inv := by
    intro s hs
    obtain ⟨i, rfl⟩ := isCubeEdge_or_iff.1 hs
    obtain ⟨h3, h4⟩ := (hD i₀).eq_of_isCircleFree (hD i) (hS i₀) (hS i)
    have h₁' := h4 ▸ h₁ i
    have h₂' := h3 ▸ h₂ i
    have hg' := h3 ▸ hg i
    exact ⟨_, hg', (hD i₀).birth_comp_stateCob (hS i₀) h₁' h₂' hg',
      (hD i₀).stateCob_comp_death (hS i₀) h₁' h₂' hg'⟩
  choose g' hg' hb hd using key
  obtain ⟨f, f', hf⟩ := (hD i₀).id_eq_add ((h₂ i₀).mono Set.inter_subset_left)
  refine ⟨S i₀, ⟨(DiskCob3l.proj _).map (hD i₀).birth, (DiskCob3l.proj _).map (hD i₀).death,
    fun s hs => (DiskCob3l.proj _).mapIso (traceIso (hg' s hs)).symm, fun s hs => ?_,
    fun s hs => ?_, (hD i₀).birth_comp_death, f, f', hf⟩, fun s hs => ?_⟩
  · rw [← Functor.map_comp, hb s hs]
    rfl
  · rw [← Functor.map_comp, hd s hs]
    rfl
  · exact IsTrace.inv (i := (DiskCob3l.proj _).mapIso (traceIso (hg' s hs))) ⟨_, hg' s hs, rfl⟩

include h' hl'

/-- Smoothings without circles that join the same points of the outer circle are isomorphic. -/
theorem exists_isTrace (ht : c.toArcDiagram.SameEnds c'.toArcDiagram m t t') :
    ∃ i : (DiskCob3l.proj (circlePoints k)).obj (state hP t) ≅
      (DiskCob3l.proj (circlePoints k)).obj (state hP' t'), IsTrace i.hom := by
  obtain ⟨g, hg⟩ := exists_carries_state hP hP' h h' hl hl' ht.1 ht.2.1 ht.2.2
  exact ⟨(DiskCob3l.proj _).mapIso (traceIso hg), g, hg, rfl⟩

/-- Saddles that are joined to the same points of the outer circle are equal, up to the isomorphisms
of their ends. -/
theorem stateCob_comp (ht : c.toArcDiagram.IsOpenState t m) (hs : c.toArcDiagram.IsOpenState s m)
    (hst : c.toArcDiagram.SameSaddle c'.toArcDiagram m' t s t' s')
    {f : (DiskCob3l.proj _).obj (state hP t) ⟶ (DiskCob3l.proj _).obj (state hP' t')}
    {f' : (DiskCob3l.proj _).obj (state hP s) ⟶ (DiskCob3l.proj _).obj (state hP' s')}
    (hf : IsTrace f) (hf' : IsTrace f') :
    (DiskCob3l.proj _).map (stateCob hP t s) ≫ f' =
      f ≫ (DiskCob3l.proj _).map (stateCob hP' t' s') := by
  obtain ⟨i, i', r, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hst
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hf'
  rw [← Functor.map_comp, ← Functor.map_comp, traceIso_hom_comp_stateCob hP hP' h h' hl hl' h7 h8 r
    h6 h5 h1 h2 h3 h4 (isCircleFree_state hP h hl ht) (isCircleFree_state hP h hl hs)]

end ArcPicture

end BarNatan
