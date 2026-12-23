/-
Saddles that split off or absorb a circle, as inclusions and projections of summands.
-/
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.DottedCircle
import Canon.Lemmas.BarNatan.JonesWenzl.Elimination
import Canon.Lemmas.BarNatan.JonesWenzl.SaddleDisks
import Canon.Lemmas.BarNatan.PlanarCrossingless

/-!
# The local moves of a cap through a crossing

A smoothing with one circle is the direct sum of two shifted copies of the smoothing without it
(`BarNatan.ShiftedDotted.exists_twoSummands_disks`).  A saddle from a pairing to the smoothing
with one circle and the same arcs is then the inclusion of a summand, and a saddle back is the
projection to the other one; nothing more is used about the two saddles than their degree and
that all their components reach the boundary, which planar composition preserves.  Together
with the elimination in short complexes this is the invariance of a cap followed by one crossing
(the kink) and by two crossings of adjacent pairs (the pair move), for both signs and on both
sides.

## Main results

* `BarNatan.ShiftedDotted.IsSaddle`: one undotted surface of degree `-1`, without closed
  components, whose components reach the boundary; `IsSaddle.map` carries this along planar
  composition with products in the other holes.
* `BarNatan.ShiftedDotted.exists_twoSummands_split`: a saddle that splits off a circle is the
  inclusion of a summand, with the other inclusion inverse to every saddle that merges it.
* `BarNatan.ShiftedDotted.exists_twoSummands_merge`: a saddle that absorbs a circle is the
  projection to a summand.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The arcs of a smoothing around one hole without marked points. -/
def Smoothing.aroundHole (O : Smoothing k) : ArcDiagram (Fin 1) (fun _ => 0) k where
  pair := Sum.map O.pair id
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact congrArg Sum.inl (O.pair_pair q)
    · exact p.elim0
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact O.pair_ne q (Sum.inl_injective h)
    · exact p.elim0
  loops := 0

/-- A smoothing around a hole without marked points is planar. -/
theorem Smoothing.aroundHole_isDrawable (O : Smoothing k) : O.aroundHole.IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz hout _ => ?_
  set f : Fin k → ℚ := fun q => (z (Sum.inl q) : ℚ) with hf
  have hfp : ∀ q, f (O.pair q) = -f q := by
    intro q
    have h2 : z (Sum.inl (O.pair q)) = -z (Sum.inl q) := hz (Sum.inl q)
    simp only [hf, h2, Int.cast_neg]
  have hsum : ∑ q, f q = 0 := by
    simp only [hf]
    exact_mod_cast hout
  have hco := O.noncrossing.sum_Iic_sub_sum_Iic O.pair_pair O.pair_ne f hfp
  refine ⟨Sum.elim (fun q => ∑ j ∈ Finset.Iic q, f j) fun y => y.2.elim0, ?_, ?_⟩
  · rintro (q | ⟨i, p⟩)
    · show ∑ j ∈ Finset.Iic ((finRotate k).symm (O.pair q)), f j = ∑ j ∈ Finset.Iic q, f j
      rw [sum_Iic_finRotate_symm f hsum, hfp]
      linarith [hco q]
    · exact p.elim0
  · rintro (q | ⟨i, p⟩)
    · exact (hco q).symm
    · exact p.elim0

/-- Circles placed into the hole of a smoothing: the smoothing with these circles. -/
def Smoothing.aroundHoleIso (O : Smoothing k) [IsEmpty O.Loop] (P : Smoothing 0) {B : Smoothing k}
    (hp : ∀ q, B.pair q = O.pair q) (e : P.Loop ≃ B.Loop) :
    (O.aroundHole.smoothing fun _ => P).Iso B where
  pair_eq q := by
    rw [O.aroundHole_isDrawable.smoothing_pair, hp]
    have ha := ArcDiagram.substArc_involutive O.aroundHole fun _ => P.toArcDiagram
    have hb := ArcDiagram.substSeam_involutive (ι := Fin 1) (ks := fun _ => 0) (k := k)
      (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
    have h := eq_or_eq_through_of_curveSetoid ha hb (z := Sum.inl (Sum.inl q))
      (y := Sum.inl (Sum.inl (O.pair q))) rfl rfl (curveSetoid_apply_a ha hb _)
    rw [ArcDiagram.through_inl_inl] at h
    rcases h with h | h
    · exact absurd (Sum.inl_injective (Sum.inl_injective h)) (O.pair_ne q)
    · exact (Sum.inl_injective (Sum.inl_injective h)).symm
  loop :=
    haveI : IsEmpty (O.aroundHole.SubstLoop fun _ => P.toArcDiagram) := by
      refine ⟨fun γ => ?_⟩
      obtain ⟨c, hc⟩ := γ
      induction c using Quotient.inductionOn with
      | _ z =>
        rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
        · exact hc _ rfl rfl
        · exact p.elim0
        · exact p.elim0
        · exact y.1.elim0
    { toFun := Sum.elim (fun l : Fin 0 => l.elim0)
        (Sum.elim (fun s => e s.2) fun γ => isEmptyElim γ)
      invFun := fun l => Sum.inr (Sum.inl ⟨0, e.symm l⟩)
      left_inv := by
        rintro (l | ⟨i, l⟩ | γ)
        · exact l.elim0
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          exact congrArg (fun l => Sum.inr (Sum.inl (⟨0, l⟩ : Σ _ : Fin 1, P.Loop)))
            (e.symm_apply_apply l)
        · exact isEmptyElim γ
      right_inv := e.apply_symm_apply }

namespace ShiftedDotted

variable {R : Type} [CommRing R] {O O' B : Smoothing k} {m m' m'' : ℤ}

/-- The morphism is one undotted surface without closed components, of degree `d`. -/
def IsUndotted (d : ℤ) (f : of R O m ⟶ of R O' m') : Prop :=
  ∃ C : Cobordism O O', f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ∧
    C.closed = 0 ∧ C.degree = d

/-- The morphism is one undotted surface of degree `-1`, without closed components, every
component of which reaches the boundary of the disk. -/
def IsSaddle (f : of R O m ⟶ of R O' m') : Prop :=
  ∃ C : Cobordism O O', f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ∧
    C.closed = 0 ∧ C.degree = -1 ∧ C.MeetsBoundary

/-- A surface of degree `-1` without closed components between two pairings is a saddle. -/
theorem isSaddle_homMk [IsEmpty O.Loop] [IsEmpty O'.Loop] (C : Cobordism O O')
    (hc : C.closed = 0) (hd : C.degree = -1)
    (h : Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ∈
      Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩) :
    IsSaddle (homMk R (X := of R O m) (Y := of R O' m') _ h) :=
  ⟨C, rfl, hc, hd, C.meetsBoundary_of_isEmpty⟩

/-- A saddle in one hole and products in the others, one of the two results having no loops,
give a saddle. -/
theorem IsSaddle.map {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (i₀ : ι) {P P' : ∀ i, Smoothing (ks i)}
    {a a' : ι → ℤ} (f : ∀ i, of R (P i) (a i) ⟶ of R (P' i) (a' i)) (h : IsSaddle (f i₀))
    (hf : ∀ i, i ≠ i₀ → IsEmpty (P i).Loop ∧ ∃ b : (P i).Iso (P' i),
      (f i).hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso b)))
    (he : IsEmpty (D.smoothing P).Loop ∨ IsEmpty (D.smoothing P').Loop) :
    IsSaddle (O := D.smoothing P) (O' := D.smoothing P') (m := ∑ i, a i) (m' := ∑ i, a' i)
      ((D.shiftedDotOp hD).map (X := fun i => of R (P i) (a i))
        (Y := fun i => of R (P' i) (a' i)) f) := by
  obtain ⟨C₀, hC₀, hc₀, hd₀, hm₀⟩ := h
  have key : ∀ i, ∃ C : Cobordism (P i) (P' i),
      (f i).hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ∧ C.closed = 0 ∧
        C.degree = (if i = i₀ then -1 else 0) ∧ C.MeetsBoundary := fun i => by
    by_cases hi : i = i₀
    · subst hi
      exact ⟨C₀, hC₀, hc₀, by rw [if_pos rfl, hd₀], hm₀⟩
    · obtain ⟨hL, b, hb⟩ := hf i hi
      have : IsEmpty (P' i).Loop := b.loop.symm.isEmpty
      exact ⟨_, hb, rfl, by rw [if_neg hi, Cobordism.degree_ofIso],
        Cobordism.meetsBoundary_of_isEmpty _⟩
  choose C hC hc hd hm using key
  refine ⟨D.map C, ?_, Finset.sum_eq_zero fun i _ => hc i, ?_, ?_⟩
  · change D.dotlMap R hD (fun i => (f i).hom) = _
    rw [← D.dotMap_ofCobordism, ← D.dotlMap_homMk R hD]
    exact congrArg (D.dotlMap R hD) (funext hC)
  · rw [D.degree_map hD, Finset.sum_congr rfl fun i _ => hd i]
    simp
  · rcases he with he | he
    · exact D.meetsBoundary_map C hm
    · exact D.meetsBoundary_map' C hm

/-- The composite of two undotted surfaces is their composite surface. -/
theorem hom_comp_eq_homMk {O'' : Smoothing k} (f : of R O m ⟶ of R O' m')
    (g : of R O' m' ⟶ of R O'' m'') {C : Cobordism O O'} {D : Cobordism O' O''}
    {E : Cobordism O O''} (hC : f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C))
    (hD : g.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism D)) (h : C.comp D = E) :
    (f ≫ g).hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism E) :=
  (congrArg₂ (fun u v => CategoryStruct.comp (obj := Cob3Dotl R k) u v) hC hD).trans
    ((Cob3Dotl.homMk_comp R _ _).trans (congrArg (Cob3Dotl.homMk R)
      ((DottedCobordism.ofCobordism_comp C D).symm.trans
        (congrArg DottedCobordism.ofCobordism h))))

/-- The disk bounded by a circle, as a morphism of degree `0`. -/
theorem homMk_mem_shiftedHom_of_deg {P P' : Smoothing k} (C : DottedCobordism P P') {a a' : ℤ}
    (h : C.deg = a - a') :
    Cob3Dotl.homMk R C ∈ Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R P, a⟩ ⟨Cob3Dotl.of R P', a'⟩ := by
  have h' := Cob3Dotl.homMk_mem_homogeneous (R := R) C
  rw [h] at h'
  exact h'

/-- The circle as two shifted copies of the empty smoothing: the dotted and the plain disk. -/
noncomputable def circleSummands (m : ℤ) :
    TwoSummands (of R (Smoothing.circles 1) m) (of R (Smoothing.circles 0) (m - 1))
      (of R (Smoothing.circles 0) (m + 1)) where
  inl := homMk R (Cob3Dotl.homMk R (DottedCobordism.cup 1))
    (homMk_mem_shiftedHom_of_deg _ (by rw [DottedCobordism.deg_cup_one]; ring))
  inr := homMk R (Cob3Dotl.homMk R (DottedCobordism.cup 0))
    (homMk_mem_shiftedHom_of_deg _ (by rw [DottedCobordism.deg_cup_zero]; ring))
  fst := homMk R (Cob3Dotl.homMk R (DottedCobordism.cap 0))
    (homMk_mem_shiftedHom_of_deg _ (by rw [DottedCobordism.deg_cap_zero]; ring))
  snd := homMk R (Cob3Dotl.homMk R (DottedCobordism.cap 1))
    (homMk_mem_shiftedHom_of_deg _ (by rw [DottedCobordism.deg_cap_one]; ring))
  inl_fst := (forget R 0).map_injective (Cob3Dotl.homMk_cup_one_comp_homMk_cap_zero R)
  inl_snd := (forget R 0).map_injective (Cob3Dotl.homMk_cup_one_comp_homMk_cap_one R)
  inr_fst := (forget R 0).map_injective (Cob3Dotl.homMk_cup_zero_comp_homMk_cap_zero R)
  inr_snd := (forget R 0).map_injective (Cob3Dotl.homMk_cup_zero_comp_homMk_cap_one R)
  total := (forget R 0).map_injective
    ((add_comm _ _).trans (Cob3Dotl.homMk_cap_comp_homMk_cup_add R))

/-- Placing into the hole of a smoothing. -/
noncomputable def intoHole (O : Smoothing k) : ShiftedDotted R 0 ⥤ ShiftedDotted R k :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R 0)) ⋙
    O.aroundHole.shiftedDotOp O.aroundHole_isDrawable

/-- Placing into the hole of a smoothing is additive. -/
instance intoHole_additive (O : Smoothing k) : (intoHole (R := R) O).Additive where
  map_add {X Y f g} := by
    have h := ArcDiagram.isSlotAdditive_shiftedDotOp (R := R) O.aroundHole
      O.aroundHole_isDrawable (fun _ => X) (fun _ => Y) (fun _ => f) 0 f g
    have hu : ∀ u : X ⟶ Y, Function.update (fun _ : Fin 1 => f) 0 u = fun _ => u := fun u =>
      funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
    rw [hu, hu, hu] at h
    exact h

/-- **Delooping.**  A smoothing with one circle is two shifted copies of the pairing without it,
by disks without dots out of the circle to the lower copy and into the circle from the upper
one. -/
theorem exists_twoSummands_disks [IsEmpty O.Loop] (a : O.Iso O') (hp : ∀ q, B.pair q = O.pair q)
    (e : Fin 1 ≃ B.Loop) (hm : m + 1 = m') (hm' : m' + 1 = m'') :
    ∃ T : TwoSummands (of R B m') (of R O m) (of R O' m''),
      IsUndotted 1 T.fst ∧ IsUndotted 1 T.inr := by
  let b : (O.aroundHole.smoothing fun _ => Smoothing.circles 1).Iso B :=
    O.aroundHoleIso (Smoothing.circles 1) hp e
  let a₀ : (O.aroundHole.smoothing fun _ => Smoothing.circles 0).Iso O :=
    O.aroundHoleIso (Smoothing.circles 0) (fun _ => rfl) (Equiv.equivOfIsEmpty (Fin 0) O.Loop)
  let T₀ := (circleSummands (R := R) m').map (intoHole O)
  refine ⟨T₀.ofIso (isoOfIso R b (Fin.sum_univ_one fun _ => m'))
    (isoOfIso R a₀ ((Fin.sum_univ_one fun _ => m' - 1).trans (by omega)))
    (isoOfIso R (a₀.trans a) ((Fin.sum_univ_one fun _ => m' + 1).trans hm')),
    ⟨(Cobordism.ofIso b.symm).comp ((O.aroundHole.map fun _ =>
      (DottedCobordism.cap 0).toCobordism).comp (Cobordism.ofIso a₀)), ?_, ?_, ?_⟩,
    ⟨(Cobordism.ofIso (a₀.trans a).symm).comp ((O.aroundHole.map fun _ =>
      (DottedCobordism.cup 0).toCobordism).comp (Cobordism.ofIso b)), ?_, ?_, ?_⟩⟩
  · change Cob3Dotl.homMk R _ ≫ O.aroundHole.dotlMap R O.aroundHole_isDrawable (fun _ => _) ≫ Cob3Dotl.homMk R _ = _
    rw [DottedCobordism.ofCobordism_comp, DottedCobordism.ofCobordism_comp,
      ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp, ← O.aroundHole.dotMap_ofCobordism,
      ← O.aroundHole.dotlMap_homMk R O.aroundHole_isDrawable]
    rfl
  · rw [Cobordism.closed_ofIso_comp, Cobordism.closed_comp_ofIso]
    rfl
  · rw [Cobordism.degree_comp, Cobordism.degree_comp, Cobordism.degree_ofIso,
      Cobordism.degree_ofIso, O.aroundHole.degree_map O.aroundHole_isDrawable]
    decide
  · change Cob3Dotl.homMk R _ ≫ O.aroundHole.dotlMap R O.aroundHole_isDrawable (fun _ => _) ≫ Cob3Dotl.homMk R _ = _
    rw [DottedCobordism.ofCobordism_comp, DottedCobordism.ofCobordism_comp,
      ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp, ← O.aroundHole.dotMap_ofCobordism,
      ← O.aroundHole.dotlMap_homMk R O.aroundHole_isDrawable]
    rfl
  · rw [Cobordism.closed_ofIso_comp, Cobordism.closed_comp_ofIso]
    rfl
  · rw [Cobordism.degree_comp, Cobordism.degree_comp, Cobordism.degree_ofIso,
      Cobordism.degree_ofIso, O.aroundHole.degree_map O.aroundHole_isDrawable]
    decide

/-- **A saddle that splits off a circle is the inclusion of a summand.**  The other inclusion is
inverse to every saddle that absorbs the circle into a pairing with the same arcs. -/
theorem exists_twoSummands_split [IsEmpty O.Loop] (hp : ∀ q, B.pair q = O.pair q)
    (e : Fin 1 ≃ B.Loop) (hm : m + 1 = m') (hm' : m' + 1 = m'') (f : of R O m ⟶ of R B m')
    (hf : IsSaddle f) :
    ∃ T : TwoSummands (of R B m') (of R O m) (of R O m''), T.inl = f ∧
      ∀ (O' : Smoothing k) (a : O.Iso O') (g : of R B m' ⟶ of R O' m''), IsSaddle g →
        T.inr ≫ g = (isoOfIso R a rfl).hom := by
  obtain ⟨T, ⟨C₁, h₁, hc₁, hd₁⟩, ⟨C₂, h₂, hc₂, hd₂⟩⟩ :=
    exists_twoSummands_disks (R := R) (Smoothing.Iso.refl O) hp e hm hm'
  obtain ⟨C, hC, hc, hd, hmb⟩ := hf
  have h : f ≫ T.fst = 𝟙 (of R O m) := by
    refine (forget R k).map_injective ?_
    refine ((hom_comp_eq_homMk f T.fst hC h₁ (Cobordism.comp_eq_ofIso (Smoothing.Iso.refl O)
      C C₁ hc hc₁ (Or.inl hmb) (by omega))).trans ?_)
    rw [Cobordism.ofIso, Cobordism.transport_refl]
    exact Cob3Dotl.homMk_id R O
  refine ⟨T.withInl f h, rfl, fun O' a g ⟨D, hD, hDc, hDd, hDm⟩ => ?_⟩
  refine (forget R k).map_injective ?_
  exact hom_comp_eq_homMk T.inr g h₂ hD
    (Cobordism.comp_eq_ofIso a C₂ D hc₂ hDc (Or.inr hDm) (by omega))

/-- **A saddle that absorbs a circle is the projection to a summand.** -/
theorem exists_twoSummands_merge [IsEmpty O.Loop] (hp : ∀ q, B.pair q = O.pair q)
    (e : Fin 1 ≃ B.Loop) (hm : m + 1 = m') (hm' : m' + 1 = m'') (g : of R B m' ⟶ of R O m'')
    (hg : IsSaddle g) :
    ∃ T : TwoSummands (of R B m') (of R O m) (of R O m''), T.snd = g := by
  obtain ⟨T, -, ⟨C₂, h₂, hc₂, hd₂⟩⟩ :=
    exists_twoSummands_disks (R := R) (Smoothing.Iso.refl O) hp e hm hm'
  obtain ⟨D, hD, hDc, hDd, hDm⟩ := hg
  have h : T.inr ≫ g = 𝟙 (of R O m'') := by
    refine (forget R k).map_injective ?_
    refine ((hom_comp_eq_homMk T.inr g h₂ hD (Cobordism.comp_eq_ofIso (Smoothing.Iso.refl O)
      C₂ D hc₂ hDc (Or.inr hDm) (by omega))).trans ?_)
    rw [Cobordism.ofIso, Cobordism.transport_refl]
    exact Cob3Dotl.homMk_id R O
  exact ⟨T.withSnd g h, rfl⟩

end ShiftedDotted

end BarNatan
