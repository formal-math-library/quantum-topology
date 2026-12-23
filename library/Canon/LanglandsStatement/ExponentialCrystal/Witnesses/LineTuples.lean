import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameMaps
import Canon.Lemmas.DerivedGeometry.DG.SemifreeInduction

/-!
# Maps of tuples of lines

A simplex of maps between tuples of free modules of rank one is known from its algebra part, its map
of positions and a cycle of degree zero for each position of the target, the value on the
generators; all of these occur, and in a composite the cycles over a position are multiplied.

## Main definitions and results

* `DerivedGeometry.lineTuple n R`: the tuples.
* `DerivedGeometry.lineSimplex ψ α v`: the simplex of maps with given values, with
  `lineSimplex_map`, `lineSimplex_id` and `lineSimplex_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul
open CommDGAlgCat (zeroCycles zeroCyclesMap)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Cycles of degree zero leave all inputs of a multilinear map. -/
theorem MultilinearMap.map_cycles {A B : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
    {M : Fin p → DGModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj}
    (f : MultilinearMap φ M S N) (c : Fin p → zeroCycles A) (x y : ∀ a, (M a).Homog)
    (h : ∀ a ∈ S, (y a).degree = (x a).degree ∧ (y a).val = (c a).1 • (x a).val) :
    f.toFun y = φ.toAlgHom (∏ a ∈ S, c a : zeroCycles A).1 • f.toFun x := by
  classical
  suffices H : ∀ U : Finset (Fin p), U ⊆ S →
      f.toFun (fun a => if a ∈ U then y a else x a) =
        φ.toAlgHom (∏ a ∈ U, c a : zeroCycles A).1 • f.toFun x by
    rw [← H S subset_rfl]
    exact f.congr' fun a ha => (if_pos ha).symm
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert a U ha ih =>
    intro hU
    rw [Finset.insert_subset_iff] at hU
    have hy := h a hU.1
    let z : ∀ b, (M b).Homog := fun b => if b ∈ U then y b else x b
    have hza : z a = x a := if_neg ha
    have e : (fun b => if b ∈ insert a U then y b else x b) =
        DGModule.slot z a ((z a).smul (c a).1 (c a).2.1) := by
      funext b
      rcases eq_or_ne b a with rfl | hb
      · rw [if_pos (Finset.mem_insert_self _ _)]
        simp [DGModule.Homog.ext_iff, hza, hy.1, hy.2]
      · simp [hb, z]
    rw [e, f.map_smul' hU.1, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      show f.toFun z = _ from ih hU.2, smul_smul, ← map_mul, Finset.prod_insert ha]
    rfl

/-- The product of a cycle of an algebra with one of a module is a cycle. -/
theorem DGModule.d_smul_eq_zero {A : DGAlgCat.{u} k} (N : DGModule A) {a : A.carrier}
    {x : N.carrier} {m : ℤ} (ha : a ∈ A.deg m) (h : A.d a = 0) (hx : N.d x = 0) :
    N.d (a • x) = 0 := by
  rw [N.d_smul x ha, h, hx, zero_smul, smul_zero, smul_zero, add_zero]

variable {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {m n p : ℕ}
  {d d' d'' : SimplexCategoryᵒᵖ}

/-- The tuple of free modules of rank one. -/
abbrev lineTuple (n : ℕ) (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreeTuple k :=
  ⟨R, FinPtd.of n, fun _ => SemifreeModule.unit R.1.obj⟩

/-- The generators, at one level of forms. -/
def lineGens (n : ℕ) (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (d : SimplexCategoryᵒᵖ)
    (a : Fin n) : (((lineTuple n R).level d).obj a).Homog :=
  ((lineTuple n R).levelModule d a).gen PUnit.unit

/-- The generators are cycles. -/
theorem d_lineGens (a : Fin n) :
    (((lineTuple n R).level d).obj a).d (lineGens n R d a).val = 0 :=
  (((lineTuple n R).levelModule d a).d_gen PUnit.unit).trans
    (Finsupp.mapRange_zero (hf := map_zero _))

section Level

variable (G : (lineTuple m R).level d ⟶ (lineTuple n S).level d')

/-- The value on the generators is a cycle. -/
theorem d_toFun_lineGens (j : Fin n) :
    (((lineTuple n S).level d').obj j).d ((G.maps j).toFun (lineGens m R d)) = 0 := by
  refine ((G.maps j).d_apply' _).trans (Finset.sum_eq_zero fun a ha => ?_)
  have e : (lineGens m R d a).boundary = ⟨_, 0, zero_mem _⟩ :=
    DGModule.Homog.ext rfl (d_lineGens (n := m) a)
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  exact (congrArg (fun z => (G.maps j).toFun (DGModule.slot (lineGens m R d) a z)) e).trans
    (IsGradedMultilinear.slot_zero (M := (lineTuple m R).levelModule d)
      (G.maps j).isGradedMultilinear ha _ _)

/-- The value on the generators has degree zero. -/
theorem toFun_lineGens_mem (j : Fin n) :
    (G.maps j).toFun (lineGens m R d) ∈ (((lineTuple n S).level d').obj j).deg 0 := by
  have e : ∑ a ∈ fibre G.indexHom j, (lineGens m R d a).degree = 0 :=
    Finset.sum_eq_zero fun _ _ => rfl
  exact e ▸ (G.maps j).mem' (lineGens m R d)

/-- The coefficient of the value on the generators. -/
def lineValue (j : Fin n) : levelCycles S d' :=
  ⟨(show PUnit.{u + 1} →₀ ((tensorForms S.1).obj d').obj.carrier from
      (G.maps j).toFun (lineGens m R d)) PUnit.unit,
    toFun_lineGens_mem G j PUnit.unit,
    (Frame.level_d_apply (ι := PUnit.{u + 1}) (S := S) (d' := d') _ PUnit.unit).symm.trans
      (congrArg (fun z : PUnit.{u + 1} →₀ ((tensorForms S.1).obj d').obj.carrier => z PUnit.unit)
        (d_toFun_lineGens G j))⟩

/-- The value on the generators is a multiple of the generator. -/
theorem toFun_lineGens (j : Fin n) : (G.maps j).toFun (lineGens m R d) =
    (show ((lineTuple n S).level d').alg.obj.carrier from (lineValue G j).1) •
      (lineGens n S d' j).val := by
  refine Finsupp.ext fun i => ?_
  exact ((congrArg ((lineValue G j).1 * ·) Finsupp.single_eq_same).trans (mul_one _)).symm

/-- A map of lines is known from its values. -/
theorem line_hom_ext {G' : (lineTuple m R).level d ⟶ (lineTuple n S).level d'}
    (hA : G.algHom = G'.algHom) (hI : G.indexHom = G'.indexHom)
    (hv : ∀ j : Fin n, lineValue G j = lineValue G' j) : G = G' := by
  refine (lineTuple m R).hom_ext_gen hA hI fun j i => ?_
  have hg : ∀ a ∈ fibre G.indexHom j, genTuple i a = lineGens m R d a := fun a ha =>
    genTuple_of_mem i ha
  have hg' : ∀ a ∈ fibre G'.indexHom j, genTuple i a = lineGens m R d a := fun a ha =>
    hg a (by rw [hI]; exact ha)
  refine ((G.maps j).congr' hg).trans (Eq.trans ?_ ((G'.maps j).congr' hg').symm)
  exact (toFun_lineGens G j).trans ((congrArg (fun v : levelCycles S d' =>
    (show ((lineTuple n S).level d').alg.obj.carrier from v.1) • (lineGens n S d' j).val)
      (hv j)).trans (toFun_lineGens G' j).symm)

/-- The values of a composite: those over one position are multiplied. -/
theorem lineValue_comp (G' : (lineTuple n S).level d' ⟶ (lineTuple p T).level d'') (l : Fin p) :
    lineValue (G ≫ G') l = zeroCyclesMap (A := (tensorForms S.1).obj d')
      (B := (tensorForms T.1).obj d'') G'.algHom (∏ j ∈ fibre G'.indexHom l, lineValue G j) *
        lineValue G' l := by
  have h₀ : ((G ≫ G').maps l).toFun (lineGens m R d) =
      (G'.maps l).toFun (MultilinearMap.values G.maps (lineGens m R d)) := by
    change ((crossing _ _ _).negOnePow : ℤ) • (G'.maps l).toFun _ = _
    have hc : crossing G.indexHom (fibre (G.indexHom ≫ G'.indexHom) l)
        (fun a => (lineGens m R d a).degree) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl
    rw [hc, Int.negOnePow_zero, Units.val_one, one_smul]
  have h₁ := (G'.maps l).map_cycles (lineValue G) (lineGens n S d')
    (MultilinearMap.values G.maps (lineGens m R d)) fun j _ =>
      ⟨(Finset.sum_eq_zero fun _ _ => rfl :
        ∑ a ∈ fibre G.indexHom j, (lineGens m R d a).degree = 0), toFun_lineGens G j⟩
  refine Subtype.ext ?_
  exact congrArg (fun z : PUnit.{u + 1} →₀ ((tensorForms T.1).obj d'').obj.carrier => z PUnit.unit)
    (h₀.trans h₁)

end Level

/-- All values occur. -/
theorem exists_line_hom (χ : (tensorForms R.1).obj d ⟶ (tensorForms S.1).obj d')
    (α : FinPtd.of.{u} m ⟶ FinPtd.of n) (v : Fin n → levelCycles S d') :
    ∃ G : (lineTuple m R).level d ⟶ (lineTuple n S).level d', G.algHom = χ ∧ G.indexHom = α ∧
      ∀ j, lineValue G j = v j := by
  have key (j : Fin n) : ∃ g : MultilinearMap χ.hom ((lineTuple m R).level d).obj (fibre α j)
      (((lineTuple n S).level d').obj j), ∀ i : Gens ((lineTuple m R).levelModule d) (fibre α j),
        g.toFun (genTuple i) = (show ((lineTuple n S).level d').alg.obj.carrier from (v j).1) •
          (lineGens n S d' j).val := by
    refine exists_multilinearMap χ.hom (fibre α j) _ _ (fun i => ?_) fun f hf _ i => ?_
    · have e : ∑ a : fibre α j, ((lineTuple m R).levelModule d a.1).degree (i a) = 0 + 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      exact (congrArg (fun z : ℤ => _ ∈ (((lineTuple n S).level d').obj j).deg z) e).mpr
        ((((lineTuple n S).level d').obj j).smul_mem (v j).2.1 (lineGens n S d' j).mem)
    · have h₀ : (((lineTuple n S).level d').obj j).d
          ((show ((lineTuple n S).level d').alg.obj.carrier from (v j).1) •
            (lineGens n S d' j).val) = 0 :=
        (((lineTuple n S).level d').obj j).d_smul_eq_zero (v j).2.1 (v j).2.2 (d_lineGens j)
      refine h₀.trans (Finset.sum_eq_zero fun a ha => ?_).symm
      have e : (genTuple (M := (lineTuple m R).levelModule d) i a).boundary = ⟨_, 0, zero_mem _⟩ :=
        (congrArg DGModule.Homog.boundary (genTuple_of_mem i ha)).trans
          (DGModule.Homog.ext rfl (d_lineGens (n := m) a))
      refine (congrArg (_ • ·) ?_).trans (smul_zero _)
      exact (congrArg (fun z => f (DGModule.slot (genTuple i) a z)) e).trans
        (IsGradedMultilinear.slot_zero (M := (lineTuple m R).levelModule d) hf ha _ _)
  choose g hg using key
  refine ⟨⟨χ, α, g⟩, rfl, rfl, fun j => ?_⟩
  have h : (g j).toFun (lineGens m R d) =
      (show ((lineTuple n S).level d').alg.obj.carrier from (v j).1) • (lineGens n S d' j).val :=
    ((g j).congr' fun a ha => (genTuple_of_mem (M := (lineTuple m R).levelModule d)
      (fun _ => PUnit.unit) ha).symm).trans (hg j fun _ => PUnit.unit)
  refine Subtype.ext ?_
  exact (congrArg (fun z : PUnit.{u + 1} →₀ ((tensorForms S.1).obj d').obj.carrier => z PUnit.unit)
    h).trans ((congrArg ((v j).1 * ·) Finsupp.single_eq_same).trans (mul_one _))

/-- The values of a restricted simplex. -/
theorem lineValue_map (F : (sHom (lineTuple m R).forms (lineTuple n S).forms).obj d) (θ : d ⟶ d')
    (j : Fin n) :
    lineValue (((sHom (lineTuple m R).forms (lineTuple n S).forms).map θ F).app d' (𝟙 d')) j =
      zeroCyclesMap ((tensorForms S.1).map θ) (lineValue (F.app d (𝟙 d)) j) := by
  have e (d : SimplexCategoryᵒᵖ) : genTuple (M := (lineTuple m R).levelModule d) (S := Finset.univ)
      (fun _ => PUnit.unit) = lineGens m R d := funext fun a => genTuple_of_mem _ (Finset.mem_univ
        a)
  have h : ((F.app d' θ).maps j).toFun (lineGens m R d') =
      (lineTuple n S).restrict θ j (((F.app d (𝟙 d)).maps j).toFun (lineGens m R d)) :=
    (congrArg ((F.app d' θ).maps j).toFun (e d').symm).trans ((restrict_maps_genTuple F θ j
      fun _ => PUnit.unit).trans (congrArg (fun z => (lineTuple n S).restrict θ j
        (((F.app d (𝟙 d)).maps j).toFun z)) (e d)))
  have hθ : ((sHom (lineTuple m R).forms (lineTuple n S).forms).map θ F).app d' (𝟙 d') =
      F.app d' θ := congrArg (F.app d') (Category.comp_id θ)
  rw [hθ]
  refine Subtype.ext ?_
  exact (congrArg (fun z : PUnit.{u + 1} →₀ ((tensorForms S.1).obj d').obj.carrier => z PUnit.unit)
    h).trans (Finsupp.mapRange_apply (hf := map_zero _))

/-- There is one simplex of maps of lines with given values. -/
theorem exists_lineSimplex (ψ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d)
    (α : FinPtd.of.{u} m ⟶ FinPtd.of n) (v : Fin n → levelCycles S d) :
    ∃ F : (tupleMaps (lineTuple m R) (lineTuple n S) : SSet.{u}).obj d,
      (algebraPart (lineTuple m R) (lineTuple n S)).app d F.1 = ψ.1 ∧
        (F.1.app d (𝟙 d)).indexHom = α ∧ ∀ j, lineValue (F.1.app d (𝟙 d)) j = v j := by
  obtain ⟨G, hA, hI, hv⟩ := exists_line_hom (m := m) (ψ.1.app d (𝟙 d)) α v
  obtain ⟨F, hF, rfl⟩ := exists_tupleSimplex (X := lineTuple m R) (Y := lineTuple n S) ψ.1 G hA
  exact ⟨⟨F, (congrArg (· ∈ (mapsUnderForms R.1 S.1).obj d) hF).mpr ψ.2⟩, hF, hI, hv⟩

/-- The simplex of maps of lines with given values. -/
def lineSimplex (ψ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d)
    (α : FinPtd.of.{u} m ⟶ FinPtd.of n) (v : Fin n → levelCycles S d) :
    (tupleMaps (lineTuple m R) (lineTuple n S) : SSet.{u}).obj d :=
  (exists_lineSimplex ψ α v).choose

/-- It is the only one. -/
theorem eq_lineSimplex {ψ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d}
    {α : FinPtd.of.{u} m ⟶ FinPtd.of n} {v : Fin n → levelCycles S d}
    (F : (tupleMaps (lineTuple m R) (lineTuple n S) : SSet.{u}).obj d)
    (hA : (algebraPart (lineTuple m R) (lineTuple n S)).app d F.1 = ψ.1)
    (hI : (F.1.app d (𝟙 d)).indexHom = α) (hv : ∀ j, lineValue (F.1.app d (𝟙 d)) j = v j) :
    F = lineSimplex ψ α v := by
  obtain ⟨hA', hI', hv'⟩ := (exists_lineSimplex (m := m) ψ α v).choose_spec
  have h := hA.trans hA'.symm
  exact Subtype.ext (tupleSimplex_ext h (line_hom_ext _ (congrArg (fun χ => χ.app d (𝟙 d)) h)
    (hI.trans hI'.symm) fun j => (hv j).trans (hv' j).symm))

/-- Equal values give equal simplices. -/
theorem lineSimplex_congr {ψ ψ' : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d}
    {α α' : FinPtd.of.{u} m ⟶ FinPtd.of n} {v v' : Fin n → levelCycles S d} (hψ : ψ = ψ')
    (hα : α = α') (hv : v = v') : lineSimplex ψ α v = lineSimplex ψ' α' v' := by
  subst hψ hα hv
  rfl

/-- The algebra part, the positions and the values of the simplex with given values. -/
theorem lineSimplex_spec (ψ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d)
    (α : FinPtd.of.{u} m ⟶ FinPtd.of n) (v : Fin n → levelCycles S d) :
    (algebraPart (lineTuple m R) (lineTuple n S)).app d (lineSimplex ψ α v).1 = ψ.1 ∧
      ((lineSimplex ψ α v).1.app d (𝟙 d)).indexHom = α ∧
        ∀ j, lineValue ((lineSimplex ψ α v).1.app d (𝟙 d)) j = v j :=
  (exists_lineSimplex ψ α v).choose_spec

/-- Restrictions of simplices of maps of lines. -/
theorem lineSimplex_map (ψ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d)
    (α : FinPtd.of.{u} m ⟶ FinPtd.of n) (v : Fin n → levelCycles S d) (θ : d ⟶ d') :
    (tupleMaps (lineTuple m R) (lineTuple n S) : SSet.{u}).map θ (lineSimplex ψ α v) =
      lineSimplex ((mapsUnderForms R.1 S.1 : SSet.{u}).map θ ψ) α fun j =>
        zeroCyclesMap ((tensorForms S.1).map θ) (v j) := by
  obtain ⟨hA, hI, hv⟩ := lineSimplex_spec (m := m) ψ α v
  refine eq_lineSimplex _ ?_ ?_ fun j => ?_
  · exact congrArg ((sHom (tensorForms R.1) (tensorForms S.1)).map θ) hA
  · refine Eq.trans ?_ hI
    have h := indexHom_restrict k (lineSimplex ψ α v).1 (𝟙 d) θ
    rw [Category.id_comp] at h
    exact (congrArg (fun ε => ((lineSimplex ψ α v).1.app d' ε).indexHom) (Category.comp_id
      θ)).trans h
  · exact (lineValue_map (lineSimplex ψ α v).1 θ j).trans (congrArg _ (hv j))

/-- The identity of a tuple of lines. -/
theorem lineSimplex_id (n : ℕ) (R : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
    lineSimplex (CoherentNerve.sId R d) (𝟙 (FinPtd.of.{u} n)) (fun _ => 1) =
      CoherentNerve.sId (C := (moduleTuples k).Obj) (lineTuple n R) d := by
  refine (eq_lineSimplex (ψ := CoherentNerve.sId R d) (CoherentNerve.sId
    (C := (moduleTuples k).Obj) (lineTuple n R) d) rfl rfl fun j => Subtype.ext ?_).symm
  exact Finsupp.single_eq_same

/-- Composites of simplices of maps of lines. -/
theorem lineSimplex_comp {R S T : (semifreeAlgebras k).Obj} (ψ : (sHom R S).obj d)
    (χ : (sHom S T).obj d) (α : FinPtd.of.{u} m ⟶ FinPtd.of n) (β : FinPtd.of.{u} n ⟶ FinPtd.of p)
    (v : Fin n → levelCycles S d) (w : Fin p → levelCycles T d) :
    CoherentNerve.sComp (C := (moduleTuples k).Obj) (X := lineTuple m R) (Y := lineTuple n S)
        (Z := lineTuple p T) (lineSimplex ψ α v) (lineSimplex χ β w) =
      lineSimplex (CoherentNerve.sComp ψ χ) (α ≫ β) fun l =>
        zeroCyclesMap (A := (tensorForms S.1).obj d) (B := (tensorForms T.1).obj d)
          (χ.1.app d (𝟙 d)) (∏ j ∈ fibre β l, v j) * w l := by
  obtain ⟨hA, hI, hv⟩ := lineSimplex_spec (m := m) ψ α v
  obtain ⟨hA', hI', hv'⟩ := lineSimplex_spec (m := n) χ β w
  refine eq_lineSimplex _ ?_ ?_ fun l => ?_
  · exact congrArg₂ (fun F G => (sHomComp (tensorForms R.1) (tensorForms S.1)
      (tensorForms T.1)).app d (F, G)) hA hA'
  · exact congrArg₂ (· ≫ ·) hI hI'
  · let G : (lineTuple m R).level d ⟶ (lineTuple n S).level d := (lineSimplex ψ α v).1.app d (𝟙 d)
    let G' : (lineTuple n S).level d ⟶ (lineTuple p T).level d := (lineSimplex χ β w).1.app d (𝟙 d)
    have e₁ : G'.algHom = χ.1.app d (𝟙 d) := congrArg (fun φ => φ.app d (𝟙 d)) hA'
    have e₂ : ∏ j ∈ fibre G'.indexHom l, lineValue G j = ∏ j ∈ fibre β l, v j :=
      (congrArg (fun γ => ∏ j ∈ fibre γ l, lineValue G j) hI').trans
        (Finset.prod_congr rfl fun j _ => hv j)
    refine (lineValue_comp G G' l).trans (congrArg₂ (· * ·) ?_ (hv' l))
    exact congrArg₂ (fun (φ : (tensorForms S.1).obj d ⟶ (tensorForms T.1).obj d) x =>
      zeroCyclesMap φ x) e₁ e₂

end DerivedGeometry

end
