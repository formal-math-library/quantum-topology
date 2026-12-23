/-
The complex composed of the complexes of the crossings of a tangle diagram.
-/
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Closure
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift

/-!
# The complex of a diagram from those of its crossings

The complexes of the crossings of a tangle diagram, composed along its arcs, form the cube of its
smoothings with its signs.

## Main results

* `BarNatan.TangleDiagram.nonempty_cubeComplex_iso_crossingsComplex`: the formal complex of the
  cube of the diagram.
* `BarNatan.nonempty_dottedKhovanovComplex_iso_crossingsComplex`: the Khovanov complex of the
  diagram, oriented in any way.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- A morphism between formal sums with a single summand is its only entry. -/
theorem exists_entry_of_eq {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} {X Y : A}
    (h₀ : M = (Mat_.embedding A).obj X) (h₁ : N = (Mat_.embedding A).obj Y) (f : X ⟶ Y) :
    ∃ (i : M.ι) (j : N.ι) (hi : M.X i = X) (hj : N.X j = Y), (∀ i', i' = i) ∧ (∀ j', j' = j) ∧
      (eqToHom h₀ ≫ (Mat_.embedding A).map f ≫ eqToHom h₁.symm) i j =
        eqToHom hi ≫ f ≫ eqToHom hj.symm := by
  subst h₀ h₁
  refine ⟨PUnit.unit, PUnit.unit, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A morphism composed with the equalities of objects given slot by slot. -/
theorem eqToHom_map_eqToHom {ι : Type} {A : ι → Type*} [∀ l, Category (A l)] {B : Type*}
    [Category B] (F : (∀ l, A l) ⥤ B) {X X' Y Y' : ∀ l, A l} (hX : ∀ l, X' l = X l)
    (hY : ∀ l, Y' l = Y l) (f : ∀ l, X' l ⟶ Y' l) :
    eqToHom (congrArg F.obj (funext hX)).symm ≫ F.map (f : X' ⟶ Y') ≫
        eqToHom (congrArg F.obj (funext hY)) =
      F.map ((fun l => eqToHom (hX l).symm ≫ f l ≫ eqToHom (hY l)) : X ⟶ Y) := by
  obtain rfl : X' = X := funext hX
  obtain rfl : Y' = Y := funext hY
  simp

/-- An equality of objects moved to the other side of an equation. -/
theorem eqToHom_comp_of_comp_eqToHom {A : Type*} [Category A] {X X' Y Y' : A} (p : X = X')
    (q : Y = Y') {f : X ⟶ Y} {h : X' ⟶ Y'} (hf : eqToHom p.symm ≫ f ≫ eqToHom q = h) :
    eqToHom p.symm ≫ f = h ≫ eqToHom q.symm := by
  subst p q
  simpa using hf

variable (R : Type) [CommRing R]

namespace ShiftedDotted

/-- The object of a smoothed crossing in its complex. -/
abbrev slotObj (ov b : Bool) : ShiftedDotted R 4 :=
  ShiftedDotted.of R (crossingSmoothing ov b) (if b then 1 else 0)

variable [Nontrivial R]

/-- A smoothing of a disk with four points has a nonzero identity. -/
theorem id_slot_ne_zero (O : Smoothing 4) (m : ℤ) :
    𝟙 (ShiftedDotted.of R O m) ≠ 0 := fun h => by
  have h' := congrArg (closeFunctor R (crossingSmoothing false false)).map h
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h'
  exact Cob3Dotl.id_ne_zero R _ (congrArg (fun f => f.hom) h')

end ShiftedDotted

open ShiftedDotted (slotObj)

section Crossing

variable [Nontrivial R]

/-- The summands of the complex of a crossing are its two smoothings, and its only nonzero entry
is the saddle. -/
theorem exists_crossingSummands (ov : Bool) :
    ∃ (w : Bool → ComplexSummand (crossingBracket R ov))
      (E : ∀ b, ((crossingBracket R ov).X (w b).1).X (w b).2 = slotObj R ov b),
      Function.Bijective w ∧ (∀ b, ((w b).1 : ℤ) = if b then 1 else 0) ∧
      (∀ b b', b = false → b' = true →
        (eqToHom (E b).symm ≫ summandD _ (w b) (w b') ≫ eqToHom (E b')).hom =
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob ov b b'))) ∧
      ∀ b b', ¬(b = false ∧ b' = true) → summandD _ (w b) (w b') = 0 := by
  have hne : (0 : ℤ) ≠ 1 := zero_ne_one
  have hrel : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have h₀ : (crossingBracket R ov).X 0 =
      (Mat_.embedding _).obj (ShiftedDotted.of R (crossingSmoothing ov false) 0) := if_pos rfl
  have h₁ : (crossingBracket R ov).X 1 =
      (Mat_.embedding _).obj (ShiftedDotted.of R (crossingSmoothing ov true) 1) :=
    (if_neg hne.symm).trans (if_pos rfl)
  have hnz : ∀ (M : Mat_ (ShiftedDotted R 4)) (O : Smoothing 4) (m : ℤ),
      M = (Mat_.embedding _).obj (ShiftedDotted.of R O m) → ¬ Limits.IsZero M := by
    rintro M O m rfl hM
    refine ShiftedDotted.id_slot_ne_zero R O m ((Mat_.embedding _).map_injective ?_)
    exact hM.eq_of_src _ _
  obtain ⟨i, j, hi, hj, huni, hunj, hentry⟩ :=
    exists_entry_of_eq h₀ h₁ (bracketSaddle R ov)
  let w : Bool → ComplexSummand (crossingBracket R ov) := fun b => match b with
    | false => ⟨⟨0, hnz _ _ _ h₀⟩, i⟩
    | true => ⟨⟨1, hnz _ _ _ h₁⟩, j⟩
  refine ⟨w, fun b => match b with | false => hi | true => hj, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b b' h
    have h' := congrArg (fun x : ComplexSummand (crossingBracket R ov) => (x.1 : ℤ)) h
    cases b <;> cases b' <;> simp [w] at h' ⊢
  · rintro ⟨⟨p, hp⟩, a⟩
    by_cases h0 : p = 0
    · subst h0
      exact ⟨false, Sigma.ext rfl (heq_of_eq (huni a).symm)⟩
    · by_cases h1 : p = 1
      · subst h1
        exact ⟨true, Sigma.ext rfl (heq_of_eq (hunj a).symm)⟩
      · exact absurd (HomologicalComplex.isZero_double_X _ _ p h0 h1) hp
  · intro b
    cases b <;> rfl
  · rintro b b' rfl rfl
    have hd : summandD _ (w false) (w true) =
        eqToHom hi ≫ bracketSaddle R ov ≫ eqToHom hj.symm :=
      (congrFun (congrFun (HomologicalComplex.double_d _ hrel hne) i) j).trans hentry
    rw [hd]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl
  · intro b b' h
    rcases b with _ | _
    · rcases b' with _ | _
      · have h00 : (crossingBracket R ov).d 0 0 = 0 :=
          HomologicalComplex.double_d_eq_zero₁ _ hrel 0 0 hne
        exact congrFun (congrFun h00 i) i
      · exact absurd ⟨rfl, rfl⟩ h
    · have h1x : ∀ q, (crossingBracket R ov).d 1 q = 0 := fun q =>
        HomologicalComplex.double_d_eq_zero₀ _ hrel 1 q hne.symm
      exact congrFun (congrFun (h1x _) j) _

end Crossing

section Entries

variable {L k : ℕ} (D : ArcDiagram (Fin L) (fun _ => 4) k) (hD : D.IsDrawable) (ov : Fin L → Bool)

/-- The smoothed crossings of a state in the holes of an arc diagram, with the sum of their
shifts. -/
def gluedObj (s : Fin L → Bool) : ShiftedDotted R k :=
  (D.shiftedDotOp hD).obj fun c => slotObj R (ov c) (s c)

variable {R ov} {w : ∀ c : Fin L, Bool → ComplexSummand (crossingBracket R (ov c))}

/-- Between two states that are not the ends of an edge the composed differential vanishes. -/
theorem aboveEntry_eq_zero (hbij : ∀ c, Function.Bijective (w c))
    (hzero : ∀ c b b', ¬(b = false ∧ b' = true) → summandD _ (w c b) (w c b') = 0)
    {s t : Fin L → Bool} (hst : ∀ c, s c = false → t ≠ Function.update s c true) :
    aboveEntry (D.shiftedDotOp (R := R) hD) (fun c => crossingBracket R (ov c))
      (fun c => w c (s c)) (fun c => w c (t c)) = 0 := by
  classical
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [show ∀ (n : ℤ) (f : (D.shiftedDotOp (R := R) hD).obj _ ⟶
      (D.shiftedDotOp (R := R) hD).obj _), f = 0 → n • f = 0 from
    fun n f hf => by rw [hf, smul_zero]]
  by_cases hl : ∃ l, l ≠ c ∧ s l ≠ t l
  · obtain ⟨l, hlc, hl⟩ := hl
    refine hF.map_eq_zero _ l ?_
    rw [if_neg hlc]
    exact dif_neg fun he => hl ((hbij l).1 he)
  · simp only [not_exists, not_and, not_not] at hl
    refine hF.map_eq_zero _ c ?_
    rw [if_pos rfl]
    refine hzero c _ _ fun hb => hst c hb.1 (funext fun l => ?_)
    by_cases hlc : l = c
    · rw [hlc, Function.update_self, hb.2]
    · rw [Function.update_of_ne hlc, hl l hlc]

/-- On an edge the composed differential is the sign of the edge times the cobordism. -/
theorem exists_hom_aboveEntry
    (E : ∀ c b, ((crossingBracket R (ov c)).X (w c b).1).X (w c b).2 = slotObj R (ov c) b)
    (hbij : ∀ c, Function.Bijective (w c))
    (hsaddle : ∀ c b b', b = false → b' = true →
      (eqToHom (E c b).symm ≫ summandD _ (w c b) (w c b') ≫ eqToHom (E c b')).hom =
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob (ov c) b b')))
    {s t : Fin L → Bool} {c : Fin L} (hc : s c = false) (ht : t = Function.update s c true) :
    ∃ g : gluedObj R D hD ov s ⟶ gluedObj R D hD ov t,
      g.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism
        (D.map fun i => crossingCob (ov i) (s i) (t i))) ∧
      eqToHom (congrArg (D.shiftedDotOp (R := R) hD).obj (funext fun l => E l (s l))).symm ≫
        aboveEntry (D.shiftedDotOp (R := R) hD) (fun l => crossingBracket R (ov l))
          (fun l => w l (s l)) (fun l => w l (t l)) ≫
        eqToHom (congrArg (D.shiftedDotOp (R := R) hD).obj (funext fun l => E l (t l))) =
        operationSign (fun l => ((w l (s l)).1 : ℤ)) c • g := by
  classical
  let F := D.shiftedDotOp (R := R) hD
  let Ω : Fin L → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ := fun l => crossingBracket R (ov l)
  have hF : IsSlotAdditive F := ArcDiagram.isSlotAdditive_shiftedDotOp R _ hD
  have hsl : ∀ l, l ≠ c → s l = t l := fun l hl => by rw [ht, Function.update_of_ne hl]
  have htc : t c = true := by rw [ht, Function.update_self]
  let fam : ∀ l, ((Ω l).X (w l (s l)).1).X (w l (s l)).2 ⟶
      ((Ω l).X (w l (t l)).1).X (w l (t l)).2 := fun l =>
    if l = c then summandD (Ω l) (w l (s l)) (w l (t l))
    else summandId (Ω l) (w l (s l)) (w l (t l))
  let g' : ∀ l, slotObj R (ov l) (s l) ⟶ slotObj R (ov l) (t l) := fun l =>
    eqToHom (E l (s l)).symm ≫ fam l ≫ eqToHom (E l (t l))
  have hg' : (fun l => (g' l).hom) = fun l => Cob3Dotl.homMk R
      (DottedCobordism.ofCobordism (crossingCob (ov l) (s l) (t l))) := by
    funext l
    by_cases hl : l = c
    · subst hl
      simp only [g', fam]
      exact hsaddle l _ _ hc htc
    · simp only [g', fam, if_neg hl]
      have key : ∀ (b b' : Bool), b = b' →
          (eqToHom (E l b).symm ≫ summandId (Ω l) (w l b) (w l b') ≫ eqToHom (E l b')).hom =
            Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob (ov l) b b')) := by
        rintro b _ rfl
        unfold summandId
        rw [dif_pos rfl, crossingCob_self]
        have hid : ∀ {X Y : ShiftedDotted R 4} (p : X = Y),
            eqToHom p.symm ≫ eqToHom rfl ≫ eqToHom p = 𝟙 Y := by
          rintro X _ rfl
          simp
        exact (congrArg (fun f => f.hom) (hid (E l b))).trans (Cob3Dotl.homMk_id R _).symm
      exact key _ _ (hsl l hl)
  refine ⟨F.map (g' : (fun l => slotObj R (ov l) (s l)) ⟶ fun l => slotObj R (ov l) (t l)), ?_, ?_⟩
  · exact (congrArg (D.dotlMap R hD
      (X := fun l => Cob3Dotl.of R (crossingSmoothing (ov l) (s l)))
      (Y := fun l => Cob3Dotl.of R (crossingSmoothing (ov l) (t l)))) hg').trans
      ((D.dotlMap_homMk R hD _).trans (congrArg (Cob3Dotl.homMk R) (D.dotMap_ofCobordism _)))
  · have h1 : aboveEntry F Ω (fun l => w l (s l)) (fun l => w l (t l)) =
        operationSign (fun l => ((w l (s l)).1 : ℤ)) c •
          F.map (fam : (fun l => ((Ω l).X (w l (s l)).1).X (w l (s l)).2) ⟶
            fun l => ((Ω l).X (w l (t l)).1).X (w l (t l)).2) := by
      unfold aboveEntry
      rw [Finset.sum_eq_single c]
      · intro l _ hl
        rw [show ∀ (n : ℤ) (f : F.obj _ ⟶ F.obj _), f = 0 → n • f = 0 from
          fun n f hf => by rw [hf, smul_zero]]
        refine hF.map_eq_zero _ c ?_
        rw [if_neg (Ne.symm hl)]
        refine dif_neg fun he => ?_
        have := (hbij c).1 he
        rw [hc, htc] at this
        exact Bool.false_ne_true this
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h1, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    exact congrArg (operationSign (fun l => ((w l (s l)).1 : ℤ)) c • ·)
      (eqToHom_map_eqToHom F (fun l => E l (s l)) (fun l => E l (t l)) fam)

end Entries

section Cube

variable {k : ℕ} (T : TangleDiagram k)

/-- The Koszul sign of an edge is the sign of the cube. -/
theorem operationSign_eq_cubeSign {L : ℕ} {s : Fin L → Bool} {c : Fin L} (hc : s c = false)
    {r : Fin L → ℤ} (hr : ∀ l, r l = if s l then 1 else 0) :
    operationSign r c = cubeSign inferInstance s (Function.update s c true) := by
  rw [cubeSign_update _ hc]
  unfold operationSign
  rw [Finset.sum_congr rfl fun l _ => hr l, Finset.sum_boole, Int.natAbs_natCast,
    Finset.filter_filter]
  congr 3
  ext i
  exact and_comm

namespace TangleDiagram

/-- The complexes of the crossings of a tangle diagram, composed along its arcs. -/
def crossingsComplex : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ :=
  boundedAboveOperation (T.arcs.shiftedDotOp T.planar)
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ T.planar) (Or.inl rfl)
    (fun i => crossingBracket R (T.oddOver i)) fun i => boundedAbove_crossingBracket R (T.oddOver i)

variable [Nontrivial R]

/-- **The complexes of the crossings make up the cube of the diagram.** Composed along the arcs of
a tangle diagram, with their homological degrees moved by `-m` and their shifts by `c`, they are the
formal complex of the cube of its smoothings. -/
theorem nonempty_cubeComplex_iso_crossingsComplex (c m : ℤ) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    Nonempty (cubeComplex (T.dottedEdge R c) (T.isCommCube_dottedEdge R c) lo so m ≅
      shiftedComplex (ShiftedDotted.shiftBy R k c) (-m) (Or.inl rfl) (T.crossingsComplex R)) := by
  classical
  suffices h : Nonempty (cubeComplex (T.dottedEdge R c) (T.isCommCube_dottedEdge R c)
      Fin.instLinearOrder so m ≅
      shiftedComplex (ShiftedDotted.shiftBy R k c) (-m) (Or.inl rfl) (T.crossingsComplex R)) from
    ⟨(BarNatan.nonempty_cubeComplex_iso _ _ lo _ so so m).some ≪≫ h.some⟩
  clear lo
  choose w E hbij hdeg hsaddle hzero using
    fun i : T.Crossing => exists_crossingSummands R (T.oddOver i)
  have hsum : ∀ s : T.State, ∑ i, ((w i (s i)).1 : ℤ) = cubeHeight s := fun s => by
    rw [Finset.sum_congr rfl fun i _ => hdeg i (s i)]
    exact Finset.sum_boole _ _
  let Ω : T.Crossing → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ :=
    fun i => crossingBracket R (T.oddOver i)
  let F := T.arcs.shiftedDotOp (R := R) T.planar
  let φ : ∀ j : ℤ, Fin (cubeLayer T.Crossing m j).card ≃ AboveIndex Ω (j - -m) := fun j =>
    Equiv.ofBijective (fun a => ⟨fun i => w i (cubeVertex so m j a i), by
      rw [hsum, (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so m j a), sub_neg_eq_add]⟩) (by
      constructor
      · intro a b h
        refine cubeVertex_injective so m j (funext fun i => (hbij i).1 ?_)
        exact congrFun (congrArg Subtype.val h) i
      · rintro ⟨x, hx⟩
        choose s hs using fun i => (hbij i).2 (x i)
        obtain ⟨a, ha⟩ := exists_cubeVertex_eq so m j s ((mem_cubeLayer_iff _ _ _).2 (by
          rw [← hsum, ← sub_neg_eq_add, ← hx]
          exact Finset.sum_congr rfl fun i _ => by rw [hs]))
        exact ⟨a, Subtype.ext (funext fun i => (congrArg (w i) (congrFun ha i)).trans (hs i))⟩)
  have hobj : ∀ s : T.State, F.obj (fun i => ((Ω i).X (w i (s i)).1).X (w i (s i)).2) =
      gluedObj R T.arcs T.planar T.oddOver s := fun s =>
    congrArg F.obj (funext fun i => E i (s i))
  let u : ∀ s : T.State, T.dottedVertex R c s ≅ (ShiftedDotted.shiftBy R k c).obj
      (gluedObj R T.arcs T.planar T.oddOver s) := fun s =>
    ShiftedDotted.isoOfEq R (Cob3Dotl.of R (T.smoothing s))
      (congrArg (· + c) (Finset.sum_boole (R := ℤ) (fun i => s i = true) _).symm)
  let v : ∀ s : T.State, T.dottedVertex R c s ≅ (ShiftedDotted.shiftBy R k c).obj
      (F.obj fun i => ((Ω i).X (w i (s i)).1).X (w i (s i)).2) := fun s =>
    u s ≪≫ (ShiftedDotted.shiftBy R k c).mapIso (eqToIso (hobj s).symm)
  have key : ∀ s t : T.State, cubeEdge (T.dottedEdge R c) Fin.instLinearOrder s t ≫ (v t).hom =
      (v s).hom ≫ (ShiftedDotted.shiftBy R k c).map
        (aboveEntry F Ω (fun i => w i (s i)) fun i => w i (t i)) := fun s t => by
    by_cases hst : IsCubeEdge s t
    · obtain ⟨i, hi, ht⟩ := hst.exists_update
      obtain ⟨g, hg, hd⟩ := exists_hom_aboveEntry T.arcs T.planar E hbij hsaddle hi ht
      rw [operationSign_eq_cubeSign hi fun l => hdeg l (s l), ← ht] at hd
      have hd' := eqToHom_comp_of_comp_eqToHom (hobj s) (hobj t) hd
      have hu : T.dottedEdge R c s t ≫ (u t).hom =
          (u s).hom ≫ (ShiftedDotted.shiftBy R k c).map g := by
        refine (ShiftedDotted.forget R k).map_injective ?_
        refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (Functor.map_comp _ _ _).symm)
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (T.forget_map_dottedEdge R c (Or.inr hst)).trans hg.symm
      rw [cubeEdge_eq _ _ hst, Preadditive.zsmul_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((u s).hom ≫ ·)
        ((congrArg (ShiftedDotted.shiftBy R k c).map hd'.symm).trans (Functor.map_comp _ _ _)))
      rw [Functor.map_comp, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      refine congrArg (cubeSign Fin.instLinearOrder s t • ·) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans (Category.assoc _ _ _))
    · have h0 := aboveEntry_eq_zero T.arcs T.planar hbij hzero (s := s) (t := t) fun i hi h =>
        hst (h ▸ isCubeEdge_update hi)
      rw [cubeEdge_eq_zero _ _ hst, h0, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  refine ⟨complexIsoOfEquiv φ (fun j a => v (cubeVertex so m j a)) fun j a b => ?_⟩
  have hK : ((cubeComplex (T.dottedEdge R c) (T.isCommCube_dottedEdge R c) Fin.instLinearOrder
      so m).d j (j + 1) : Mat_.Hom _ _) a b = cubeEdge (T.dottedEdge R c) Fin.instLinearOrder
        (cubeVertex so m j a) (cubeVertex so m (j + 1) b) :=
    congrFun (congrFun (cubeComplex_d _ _ _ so m j) a) b
  have hL : ((shiftedComplex (ShiftedDotted.shiftBy R k c) (-m) (Or.inl rfl)
      (T.crossingsComplex R)).d j (j + 1) : Mat_.Hom _ _) (φ j a) (φ (j + 1) b) =
      (ShiftedDotted.shiftBy R k c).map (aboveEntry F Ω
        (fun i => w i (cubeVertex so m j a i)) fun i => w i (cubeVertex so m (j + 1) b i)) :=
    congrArg (ShiftedDotted.shiftBy R k c).map (congrFun (congrFun
      (show (T.crossingsComplex R).d (j - -m) (j + 1 - -m) = aboveD F Ω _ _ _ from
        if_pos (show j - -m + 1 = j + 1 - -m by ring)) (φ j a)) (φ (j + 1) b))
  exact (congrArg (· ≫ (v (cubeVertex so m (j + 1) b)).hom) hK).trans ((key _ _).trans
    (congrArg ((v (cubeVertex so m j a)).hom ≫ ·) hL.symm))

end TangleDiagram

/-- **The Khovanov complex of a diagram from those of its crossings**: moved down by the number of
negative crossings, with the shifts that the signs of the crossings prescribe. -/
theorem nonempty_dottedKhovanovComplex_iso_crossingsComplex [Nontrivial R] {s : List Bool}
    (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((dottedKhovanovComplex R T lo so).obj ≅
      shiftedComplex (ShiftedDotted.shiftBy R s.length (T.numPositive - 2 * T.numNegative))
        (-T.numNegative) (Or.inl rfl) (T.toTangleDiagram.crossingsComplex R)) :=
  (T.toTangleDiagram.nonempty_cubeComplex_iso_crossingsComplex R _ _ lo so).map fun e =>
    (ObjectProperty.ι _).mapIso (dottedKhovanovComplexIso R T lo so) ≪≫ e

end Cube

end BarNatan

end
