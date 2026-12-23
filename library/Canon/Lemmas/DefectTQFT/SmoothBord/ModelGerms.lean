/-
The neighbourhoods that adjacency maps allow, found in complexes modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Induction
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalModels
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts
import Canon.Lemmas.OrientedStratified.LineProduct

/-!
# Germs of the neighbourhoods that adjacency maps allow

Let the defect data `D` triangulate the system `F` of adjacency maps for manifolds with smooth
strata.  Each neighbourhood that `F` allows looks around each of its points like a complex around a
vertex modelled on `D`, and so does it for all such vertices with the same label and sign.

## Main definition and results

* `DefectTQFT.StratifiedComplex.HasGerm`: a complex and a stratified manifold agree around points.
* `DefectTQFT.StratifiedComplex.hasGerm_of_isModelledAt`: modelled vertices with the label and the
  sign of a point of a neighbourhood that `F` allows.
* `DefectTQFT.StratifiedComplex.exists_hasGerm`: there are such vertices.
-/

open Set Filter Topology SignedModel OrientedStratified Stratification
open FurtherTheory.PointDefects

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

section Germ

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {p : P.Space}
  {q : Q.Space} {C : ∀ j, Set (Fin j → ℝ)} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification C d X} {l : X → Σ i, L i} {x : X}

/-- Around its point `p` the complex `P` is identified with an open part of the manifold with strata
`S` and labels `l`, the point being `x`. -/
def HasGerm (P : StratifiedComplex L c) (p : P.Space) (S : Stratification C d X)
    (l : X → Σ i, L i) (x : X) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (R : Stratification C d Z) (φ : Z → X) (f : Z → P.Space)
    (z : Z), φ.Injective ∧ (∀ z, R.IsOrientedIsoAt S φ z) ∧ φ z = x ∧ f z = p ∧
      P.IsOpenPart R (l ∘ φ) f

theorem IsOpenPart.hasGerm {f : X → P.Space} (h : P.IsOpenPart S l f) (x : X) :
    P.HasGerm (f x) S l x :=
  ⟨X, _, S, id, f, x, Function.injective_id, isOrientedIsoAt_id S, rfl, rfl, h⟩

namespace HasGerm

theorem comp (h : P.HasGerm p S l x) {S' : Stratification C d Y} {l' : Y → Σ i, L i}
    {ψ : X → Y} (hψ : ψ.Injective) (hS : ∀ x, S.IsOrientedIsoAt S' ψ x)
    (hl : ∀ x, l' (ψ x) = l x) : P.HasGerm p S' l' (ψ x) := by
  obtain ⟨Z, _, R, φ, f, z, hφ, hR, rfl, rfl, hf⟩ := h
  refine ⟨Z, _, R, ψ ∘ φ, f, z, hψ.comp hφ, fun z => (hR z).comp (hS _), rfl, rfl, ?_⟩
  rwa [show l' ∘ ψ ∘ φ = l ∘ φ from funext fun z => hl _]

/-- Around a vertex in a stratum of positive dimension a complex is determined by the link and the
label. -/
theorem of_link (h : P.HasGerm p S l x) (hd : d + c = n) {v w : ℕ} {y : Σ i, L i}
    (hy : c < y.1) (hv : P.label {v} = some y) (hw : Q.label {w} = some y)
    (e : Equivalent (P.link v) (Q.link w)) (hp : p.1 = Pi.single v 1)
    (hq : q.1 = Pi.single w 1) : Q.HasGerm q S l x := by
  refine of_equivalent_link (motive := fun {P} p => P.HasGerm p S l x) (fun E p h => ?_)
    (fun {P Q v} hA p q hp hq h => ?_) hy hv hw e hp hq h <;>
    obtain ⟨Z, _, R, φ, f, z, hφ, hR, hz, rfl, hf⟩ := h
  · exact ⟨Z, _, R, φ, E.toHomeomorph ∘ f, z, hφ, hR, hz, rfl, hf.comp_iso hd E⟩
  · let i : {y : Z // 0 < (f y).1 v} → Z := Subtype.val
    have hi : IsOpenEmbedding i :=
      ((isOpen_star v).preimage hf.isOpenEmbedding.continuous).isOpenEmbedding_subtypeVal
    have hiR := isOrientedIsoAt_comap R i hi
    exact ⟨_, _, R.comap i hi, φ ∘ i, _, ⟨z, hp⟩, hφ.comp hi.injective,
      fun y => (hiR y).comp (hR _), hz, Subtype.ext hq.symm,
      hA.isOpenPart (hf.comp hi.injective hiR) fun y => y.2⟩

end HasGerm

end Germ

/-- There are cones on a complex with an apex of any label and sign. -/
theorem exists_apex {n c : ℕ} {L : Fin (n + 1) → Type u} (J : StratifiedComplex L (c + 1))
    (y : Σ i, L i) (hy : c ≤ y.1) (ε : ℤˣ) : ∃ (P : StratifiedComplex L c) (a : ℕ),
      P.label {a} = some y ∧ (P.IsTop {a} → P.orient {a} = ε) ∧ P.link a = J := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset J.vertexFinset
  rw [mem_vertexFinset] at ha
  have h1 (K : StratifiedComplex L (c + 1)) : (coneOver K a y hy).orient {a} = 1 := by
    simp only [coneOver, topOrient]
    split_ifs <;> rfl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨_, a, if_pos rfl, fun _ => h1 J, link_coneOver ha y hy⟩
  · refine ⟨(coneOver J.reverse a y hy).reverse, a, if_pos rfl, fun h => ?_, ?_⟩
    · rw [orient_reverse (isTop_reverse.1 h), h1]
    · rw [link_reverse, link_coneOver (K := J.reverse) ha, reverse_reverse_eq]

/-- A point of a stratified manifold has one sign at most. -/
theorem exists_sign_eq {n : ℕ} {X : Type} [TopologicalSpace X] (S : Stratification fullSpace n X)
    (x : X) : ∃ ε : ℤˣ, ∀ σ, S.HasTopCoordinates 0 σ 0 x → σ = ε := by
  by_cases h : ∃ σ, S.HasTopCoordinates 0 σ 0 x
  · obtain ⟨ε, hx, hε⟩ := h
    exact ⟨ε, fun σ ⟨_, hσ⟩ => MaximalAtlas.HasSign.unique smoothGroupoid_le_degreeGroupoid
      (a := S.strataAtlas 0) hσ hε⟩
  · exact ⟨1, fun σ hσ => absurd ⟨σ, hσ⟩ h⟩

/-- Cone points. -/
theorem hasGerm_cone {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (hv : IsModelledAt D.adjacency P v) {y : D.Label 0}
    (hy : P.label {v} = some ⟨0, y⟩) {S : modelledSpheres ((adjacencyLevel n).models F.1)}
    (hS : Quot.mk _ S = F.2.1 y (P.orient {v})) {p : P.Space} (hp : p.1 = Pi.single v 1) :
    P.HasGerm p (S.1.cone y (P.orient {v})).toStratification (S.1.cone y (P.orient {v})).label
      0 := by
  obtain ⟨Q, M, h, ⟨E⟩, hM, hh⟩ := exists_link_triangulation hF hv hy
  obtain ⟨k, hk⟩ := SphereClass.mk_eq_mk_iff.1 (hS.trans hM.symm)
  have hφ : Q.IsOpenPart S.1.toStratification S.1.label (h.symm ∘ k) :=
    (funext fun x => (hk x).2 : M.1.label ∘ k = S.1.label) ▸
      (hh.isOpenPart rfl M.2.2.2.1 fun x => ⟨_, rfl, M.1.mem_stratum x⟩).comp k.injective
        fun x => (hk x).1
  have E' : Iso (raise Q) (P.link v).reverse := .symm (reverse_reverse_eq (raise Q) ▸ E.reverse)
  obtain ⟨ρ, f, hρ, h01, hf, -, hf0, hfφ⟩ := exists_coneEmbedding (mem_faces.2 (hy ▸ rfl))
    (k.trans (h.symm.trans ((raiseSpace Q).trans E'.toHomeomorph))) one_pos
  rw [← show f 0 = p from Subtype.ext (hf0.trans hp.symm)]
  exact (isOpenPart_cone hy S.2.2.2.1 S.2.2.1 (hφ.raise.comp_iso rfl E') hρ h01 hf hf0
    hfφ).hasGerm 0

/-- Points of products with the line. -/
theorem hasGerm_prodLine {n : ℕ} {D : DefectData.{u} (n + 1)}
    {T : Decorated fullSpace (tail D).Label (Euc n)} {y : Euc n}
    (ih : ∀ {P : StratifiedComplex (tail D).Label 0} {v : ℕ},
      IsModelledAt (tail D).adjacency P v → P.label {v} = some (T.label y) →
      (∀ σ, T.HasTopCoordinates 0 σ 0 y → σ = P.orient {v}) → ∀ {p : P.Space},
        p.1 = Pi.single v 1 → P.HasGerm p T.toStratification T.label y)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (hv : IsModelledAt D.adjacency P v)
    (hx : P.label {v} = some (Decorated.raise (T.label y))) (s : (univ : Set ℝ))
    {p : P.Space} (hp : p.1 = Pi.single v 1) :
    P.HasGerm p T.toStratification.prodLine (fun y => Decorated.raise (T.label y.1)) (y, s) := by
  obtain ⟨ε, hε⟩ := exists_sign_eq T.toStratification y
  obtain ⟨J, a, r, W, i, o, g, w, q, ha, hay, hao, hr, hW, hw, e, hq, hqr⟩ :=
    exists_isProduct hv hx ε
  refine HasGerm.of_link ?_ (Nat.add_zero _) (Nat.succ_pos _) hw hx e hq hp
  obtain ⟨Z, _, R, φ, f, z, hφ, hR, rfl, rfl, hf⟩ := ih ha hay (fun σ hσ => (hε σ hσ).trans
    (hao ⟨_, hay, congrArg (· + 1) (T.stratum_unique hσ.1 (T.mem_stratum y))⟩).symm) hr
  obtain ⟨F, hF, -, hFs⟩ := hW.exists_isOpenPart hf.raise le_rfl le_rfl ⟨one_pos, one_lt_two⟩ s
  exact ⟨_, _, R.prodLine, Prod.map φ id, F, (z, s), hφ.prodMap Function.injective_id,
    fun y => (hR y.1).prodLine y.2, rfl, hW.injective ((hFs z).trans hqr.symm), hF⟩

/-- Each neighbourhood that `F` allows looks around each of its points like the complexes modelled
on `D` around a vertex with the label and the sign of the point. -/
theorem hasGerm_of_isModelledAt : ∀ {n : ℕ} {D : DefectData.{u} n}
    {F : (adjacencyLevel.{u} n).Maps D.Label} (_ : D.IsTriangulationOf F)
    {T : Decorated fullSpace D.Label (Euc n)} (_ : T ∈ (adjacencyLevel n).models F) (y : Euc n)
    {P : StratifiedComplex D.Label 0} {v : ℕ} (_ : IsModelledAt D.adjacency P v)
    (_ : P.label {v} = some (T.label y))
    (_ : ∀ σ, T.HasTopCoordinates 0 σ 0 y → σ = P.orient {v}) {p : P.Space}
    (_ : p.1 = Pi.single v 1), P.HasGerm p T.toStratification T.label y
  | 0, _, _, _, T, hT, y, P, v, _, hx, ho, p, hp => by
    obtain rfl := Subsingleton.elim 0 y
    refine (isOpenPart_zero hp hT hx fun {e} he ⟨w, hw⟩ hz => ?_).hasGerm 0
    obtain rfl := Subsingleton.elim 0 w
    refine ho _ ⟨hw, e, he, hz, id, ?_, .of_forall fun _ => Subsingleton.elim _ _⟩
    rw [Int.units_mul_self]
    exact hasLocalDegree_id _
  | n + 1, D, F, hF, _, hT, y, P, v, hv, hx, ho, p, hp => by
    rcases hT with ⟨T, hT, rfl⟩ | ⟨x, ε, S, hS, rfl⟩
    · let k := eucProdHomeomorph n
      have h1 := (hasGerm_prodLine (fun h => hasGerm_of_isModelledAt hF.1 hT (k y).1 h) hv hx
        (k y).2 hp).comp k.symm.injective (S' := T.toStratification.lineCylinder)
        (l' := T.lineCylinder.label) (fun z => ?_) fun z => ?_
      · rwa [show k.symm ((k y).1, (k y).2) = y from k.symm_apply_apply y] at h1
      · have h2 := (isOrientedIsoAt_comap T.toStratification.prodLine k k.isOpenEmbedding
          (k.symm z)).of_comp_right
            ((isOrientedIsoAt_id T.toStratification.lineCylinder _).congr
              (.of_forall k.symm_apply_apply))
        rwa [k.apply_symm_apply] at h2
      · exact congrArg (fun z => Decorated.raise (T.label z.1)) (k.apply_symm_apply z)
    · rcases eq_or_ne y 0 with rfl | hy
      · obtain rfl := ho ε (hasTopCoordinates_cone_zero S.1.toStratification ε 0)
        exact hasGerm_cone hF hv (hx.trans (congrArg some (dif_pos rfl))) hS hp
      obtain ⟨T, hT, f, hf, ⟨z, hz⟩, hfS⟩ := S.2.2.2.2 (direction y hy)
      have hl (d : UnitSphere n) (s : ℝ) : (S.1.cone x ε).label (Real.exp s • d) =
          Decorated.raise (S.1.label d) := by
        refine (dif_neg (exp_smul_ne_zero s d)).trans ?_
        rw [direction_exp_smul]
      have hyz : Real.exp (Real.log ‖y‖) • (f z : Euc (n + 1)) = y := by
        rw [hz]
        simp [direction, smul_smul, Real.exp_log (norm_pos_iff.2 hy), hy]
      have h1 := (hasGerm_prodLine (fun h => hasGerm_of_isModelledAt hF.1 hT z h) hv
        (hx.trans (congrArg some ?_)) ⟨Real.log ‖y‖, trivial⟩ hp).comp
          (S' := (S.1.cone x ε).toStratification) (l' := (S.1.cone x ε).label)
          (ψ := fun q => Real.exp q.2.1 • (f q.1 : Euc (n + 1))) ?_ (fun q =>
            ((hfS q.1).1.prodLine q.2).comp
              (isOrientedIsoAt_cone_radial S.1.toStratification S.2.2.1 ε (f q.1, q.2)))
          fun q => (hl _ _).trans (congrArg _ (hfS q.1).2)
      · rwa [hyz] at h1
      · rw [← hyz, hl, (hfS z).2]
      · exact isOpenEmbedding_exp_smul.injective.comp (hf.injective.prodMap Function.injective_id)

/-- There are modelled vertices of each label and sign. -/
theorem exists_isModelledAt {n : ℕ} (D : DefectData.{u} n) (x : Σ i, D.Label i) (ε : ℤˣ) :
    ∃ (P : StratifiedComplex D.Label 0) (a : ℕ), IsModelledAt D.adjacency P a ∧
      P.label {a} = some x ∧ (P.IsTop {a} → P.orient {a} = ε) := by
  have ht {P : StratifiedComplex D.Label 0} {a : ℕ} (ha : P.label {a} = some x)
      (h0 : (x.1 : ℕ) = 0) : P.IsTop {a} := ⟨x, ha, congrArg (· + 1) h0.symm⟩
  rcases Fin.eq_castSucc_or_eq_last x.1 with ⟨i, hi⟩ | hx
  · obtain ⟨_, y⟩ := x
    obtain rfl : _ = i.castSucc := hi
    obtain ⟨S, hS, -⟩ := D.exists_isDefectSphere i y (if (i : ℕ) = 0 then ε else 1)
    obtain ⟨P, a, ha, hao, hP⟩ := exists_apex (joinSphere 1 ⟨i.castSucc, y⟩ 1 S)
      ⟨i.castSucc, y⟩ (Nat.zero_le _) ε
    refine ⟨P, a, ⟨_, 1, ha, Nat.zero_le _, .inr ⟨i, y, _, S, rfl, hS, fun h => ?_, fun h => ?_,
      fun _ => rfl, hP ▸ equivalence_equivalent.refl _⟩⟩, ha, hao⟩
    · rw [if_pos h, one_mul, hao (ht ha h)]
    · rw [if_neg h.ne']
  · obtain ⟨P, a, ha, hao, hP⟩ := exists_apex
      (joinSphere 1 x ε (empty D.Label (x.1 + 1))) x (Nat.zero_le _) ε
    exact ⟨P, a, ⟨x, ε, ha, Nat.zero_le _, .inl ⟨hx, fun h => (hao (ht ha h)).symm,
      hP ▸ equivalence_equivalent.refl _⟩⟩, ha, hao⟩

/-- Each neighbourhood that `F` allows looks around each of its points like a complex modelled on
`D` around a vertex. -/
theorem exists_hasGerm {n : ℕ} {D : DefectData.{u} n} {F : (adjacencyLevel.{u} n).Maps D.Label}
    (hF : D.IsTriangulationOf F) {T : Decorated fullSpace D.Label (Euc n)}
    (hT : T ∈ (adjacencyLevel n).models F) (y : Euc n) :
    ∃ (P : StratifiedComplex D.Label 0) (a : ℕ) (p : P.Space), IsModelledAt D.adjacency P a ∧
      p.1 = Pi.single a 1 ∧ P.HasGerm p T.toStratification T.label y := by
  obtain ⟨ε, hε⟩ := exists_sign_eq T.toStratification y
  obtain ⟨P, a, hP, ha, hao⟩ := exists_isModelledAt D (T.label y) ε
  refine ⟨P, a, ⟨_, single_mem_points (mem_faces.2 (ha ▸ rfl))⟩, hP, rfl,
    hasGerm_of_isModelledAt hF hT y hP ha (fun σ hσ => (hε σ hσ).trans (hao ⟨_, ha, ?_⟩).symm) rfl⟩
  exact congrArg (· + 1) (T.stratum_unique hσ.1 (T.mem_stratum y))

end DefectTQFT.StratifiedComplex
