import Canon.Lemmas.DerivedGeometry.ReducedPoints.QuotientByPowers
import Canon.Lemmas.DerivedGeometry.ReducedPoints.StageSemifree
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerComparison
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The formal completion of an ordinary algebra at an ideal, on mapping spaces

Let `D` be a Noetherian algebra, `J` an ideal and `C` a tower of algebras onto which `D` surjects
with kernels cofinal among the powers of `J`. Two such towers give the same colimit of mapping
spaces, and one of them is the tower of `H₀` of the Koszul algebras of powers of generators of
`J`. So if `χ : D → A` kills `J` and the kernel of `H₀(S) → A` is nilpotent, the maps to `S` with
class `χ` out of the resolutions of the stages have as colimit, up to weak equivalence, those out
of the resolution of `D`.

## Main results

* `CommDGAlgCat.exists_factor`: factorisation through a surjection of dg algebras.
* `ReducedPoints.isWeakEquivalence_desc_of_cofinal`: cofinal towers of quotients.
* `ReducedPoints.isWeakEquivalence_desc_powers`: the completion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DirectSum DerivedGeometry CommDGAlgCat

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {X Y Z : CommDGAlgCat.{u} k}

/-- A map of dg algebras that kills the kernel of a surjection factors through it. -/
theorem exists_factor (f : X ⟶ Y) (hf : Function.Surjective f.hom.toAlgHom) (g : X ⟶ Z)
    (h : ∀ x, f.hom.toAlgHom x = 0 → g.hom.toAlgHom x = 0) : ∃ u, f ≫ u = g := by
  choose σ hσ using hf
  have hu₀ : ∀ {x y}, f.hom.toAlgHom x = y → g.hom.toAlgHom (σ y) = g.hom.toAlgHom x :=
    fun {x y} e => sub_eq_zero.1 <| (map_sub _ _ _).symm.trans <| h _ <| by
      rw [map_sub, hσ, e, sub_self]
  let u : Y.obj.carrier →ₐ[k] Z.obj.carrier :=
    { toFun := fun y => g.hom.toAlgHom (σ y)
      map_one' := (hu₀ (map_one _)).trans (map_one _)
      map_mul' := fun a b => (hu₀ (by rw [map_mul, hσ, hσ])).trans (map_mul _ _ _)
      map_zero' := (hu₀ (map_zero _)).trans (map_zero _)
      map_add' := fun a b => (hu₀ (by rw [map_add, hσ, hσ])).trans (map_add _ _ _)
      commutes' := fun c => (hu₀ (f.hom.toAlgHom.commutes c)).trans (g.hom.toAlgHom.commutes c) }
  have hu : ∀ x, u (f.hom.toAlgHom x) = g.hom.toAlgHom x := fun x => hu₀ rfl
  refine ⟨ObjectProperty.homMk { toAlgHom := u, map_mem := fun {m y} hy => ?_, map_d := fun y => ?_ },
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext hu))⟩
  · obtain ⟨x, rfl⟩ : ∃ x, f.hom.toAlgHom x = y := ⟨σ y, hσ y⟩
    rw [← decompose_of_mem_same _ hy, ← map_decompose, hu]
    exact g.hom.map_mem (decompose X.obj.deg x m).2
  · obtain ⟨x, rfl⟩ : ∃ x, f.hom.toAlgHom x = y := ⟨σ y, hσ y⟩
    rw [← f.hom.map_d, hu, hu]
    exact g.hom.map_d x

/-- A surjection of dg algebras is cancelled on the left. -/
theorem eq_of_comp_eq_of_surjective {f : X ⟶ Y} (hf : Function.Surjective f.hom.toAlgHom)
    {u v : Y ⟶ Z} (h : f ≫ u = f ≫ v) : u = v := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun y => ?_))
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun φ : X ⟶ Z => φ.hom.toAlgHom x) h

end CommDGAlgCat

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S X : CommDGAlgCat.{u} k}

section Cofinal

variable {C C' : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k} (p : (Functor.const ℕᵒᵖ).obj X ⟶ C)
  (p' : (Functor.const ℕᵒᵖ).obj X ⟶ C')
  (K : (mapsUnderForms ((resolve k).obj X) S : SSet.{u}).Subcomplex)

/-- A map between stages of two towers under `X`, on mapping spaces. -/
noncomputable def stageMap {i j : ℕ} (v : C'.obj (op i) ⟶ C.obj (op j))
    (hv : p'.app (op i) ≫ v = p.app (op j)) :
    (towerMaps (resolveBase p) K).obj j ⟶ (towerMaps (resolveBase p') K).obj i :=
  SSet.Subcomplex.lift ((K.preimage _).ι ≫ mapsPrecomp S ((resolve k).map v)) (by
    rintro d _ ⟨φ, rfl⟩
    show (mapsPrecomp S ((resolve k).map (p'.app (op i)))).app d
      ((mapsPrecomp S ((resolve k).map v)).app d φ.1) ∈ K.obj d
    rw [mapsPrecomp_comp_apply S _ _
      (((resolve k).map_comp _ _).symm.trans (congrArg (resolve k).map hv))]
    exact φ.2)

/-- The maps between stages commute with the restrictions to `X`. -/
theorem stageMap_cocone {i j : ℕ} (v : C'.obj (op i) ⟶ C.obj (op j))
    (hv : p'.app (op i) ≫ v = p.app (op j)) :
    stageMap p p' K v hv ≫ (towerMapsCocone (resolveBase p') K).ι.app i =
      (towerMapsCocone (resolveBase p) K).ι.app j := by
  ext d φ
  exact Subtype.ext (mapsPrecomp_comp_apply S _ _
    (((resolve k).map_comp _ _).symm.trans (congrArg (resolve k).map hv)) d φ.1)

variable {p p'} (hp' : ∀ i : ℕ, Function.Surjective (p'.app (op i)).hom.toAlgHom)

include hp' in
/-- Two maps between stages agree in the colimit. -/
theorem stageMap_ι {i i' j : ℕ} (v : C'.obj (op i) ⟶ C.obj (op j))
    (hv : p'.app (op i) ≫ v = p.app (op j)) (v' : C'.obj (op i') ⟶ C.obj (op j))
    (hv' : p'.app (op i') ≫ v' = p.app (op j)) :
    stageMap p p' K v hv ≫ colimit.ι (towerMaps (resolveBase p') K) i =
      stageMap p p' K v' hv' ≫ colimit.ι (towerMaps (resolveBase p') K) i' := by
  obtain ⟨n, hi, hi'⟩ : ∃ n, i ≤ n ∧ i' ≤ n := ⟨max i i', le_max_left _ _, le_max_right _ _⟩
  rw [← colimit.w _ (homOfLE hi), ← colimit.w _ (homOfLE hi'), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext d φ
  refine Subtype.ext ?_
  show (mapsPrecomp S ((resolve k).map (C'.map (homOfLE hi).op))).app d
      ((mapsPrecomp S ((resolve k).map v)).app d φ.1) =
    (mapsPrecomp S ((resolve k).map (C'.map (homOfLE hi').op))).app d
      ((mapsPrecomp S ((resolve k).map v')).app d φ.1)
  rw [mapsPrecomp_comp_apply S _ _ ((resolve k).map_comp _ _).symm,
    mapsPrecomp_comp_apply S _ _ ((resolve k).map_comp _ _).symm,
    eq_of_comp_eq_of_surjective (hp' n) (u := C'.map (homOfLE hi).op ≫ v)
      (v := C'.map (homOfLE hi').op ≫ v')]
  have h : ∀ {m : ℕ} (h : m ≤ n), p'.app (op n) ≫ C'.map (homOfLE h).op = p'.app (op m) :=
    fun h => (p'.naturality _).symm.trans (Category.id_comp _)
  rw [← Category.assoc, h, hv, ← Category.assoc, h, hv']

include hp' in
/-- Every stage of one tower mapping under `X` from a stage of the other, one colimit maps to the
other over `X`. -/
theorem exists_colimitMap (h : ∀ j, ∃ i, ∃ v, p'.app (op i) ≫ v = p.app (op j)) :
    ∃ m : colimit (towerMaps (resolveBase p) K) ⟶ colimit (towerMaps (resolveBase p') K),
      (∀ {i j} (v : C'.obj (op i) ⟶ C.obj (op j)) (hv : p'.app (op i) ≫ v = p.app (op j)),
        colimit.ι _ j ≫ m = stageMap p p' K v hv ≫ colimit.ι _ i) ∧
      m ≫ colimit.desc _ (towerMapsCocone (resolveBase p') K) =
        colimit.desc _ (towerMapsCocone (resolveBase p) K) := by
  choose φ v hv using h
  let r : Cocone (towerMaps (resolveBase p) K) :=
    { pt := colimit (towerMaps (resolveBase p') K)
      ι :=
        { app := fun j => stageMap p p' K (v j) (hv j) ≫ colimit.ι _ (φ j)
          naturality := fun j l g => by
            have e : p'.app (op (φ l)) ≫ v l ≫ C.map g.op = p.app (op j) := by
              rw [← Category.assoc, hv]
              exact (p.naturality g.op).symm.trans (Category.id_comp _)
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine Eq.trans ?_ (stageMap_ι K hp' (v l ≫ C.map g.op) e (v j) (hv j))
            rw [← Category.assoc]
            refine congrArg (· ≫ _) ?_
            ext d x
            exact Subtype.ext (mapsPrecomp_comp_apply S _ _
              ((resolve k).map_comp _ _).symm d x.1) } }
  refine ⟨colimit.desc _ r, fun {i j} w hw => ?_, colimit.hom_ext fun j => ?_⟩
  · rw [colimit.ι_desc]
    exact stageMap_ι K hp' _ _ w hw
  · refine (colimit.ι_desc_assoc r _ _).trans (Eq.trans ?_
      (colimit.ι_desc (towerMapsCocone (resolveBase p) K) j).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (stageMap p p' K (v j) (hv j) ≫ ·)
      (colimit.ι_desc (towerMapsCocone (resolveBase p') K) (φ j))).trans
        (stageMap_cocone p p' K (v j) (hv j)))

variable (hp : ∀ i : ℕ, Function.Surjective (p.app (op i)).hom.toAlgHom)

include hp hp' in
/-- **Cofinal towers of quotients.** If each stage of each of two towers of quotients of `X`
receives a map under `X` from the other, one comparison with `X` is a weak equivalence if the
other is. -/
theorem isWeakEquivalence_desc_of_cofinal (h : ∀ j, ∃ i, ∃ v, p'.app (op i) ≫ v = p.app (op j))
    (h' : ∀ j, ∃ i, ∃ v, p.app (op i) ≫ v = p'.app (op j))
    (hw : HigherCat.IsWeakEquivalence
      (colimit.desc _ (towerMapsCocone (resolveBase p') K))) :
    HigherCat.IsWeakEquivalence (colimit.desc _ (towerMapsCocone (resolveBase p) K)) := by
  obtain ⟨m, hm, e⟩ := exists_colimitMap K hp' h
  obtain ⟨m', hm', -⟩ := exists_colimitMap K hp h'
  have key : ∀ {C₀ C₁ : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k} {q : (Functor.const ℕᵒᵖ).obj X ⟶ C₀}
      {q' : (Functor.const ℕᵒᵖ).obj X ⟶ C₁} {i j l : ℕ} (v : C₁.obj (op i) ⟶ C₀.obj (op j))
      (hv : q'.app (op i) ≫ v = q.app (op j)) (v' : C₀.obj (op l) ⟶ C₁.obj (op i))
      (hv' : q.app (op l) ≫ v' = q'.app (op i)),
      (∀ n : ℕ, Function.Surjective (q.app (op n)).hom.toAlgHom) →
      stageMap q q' K v hv ≫ stageMap q' q K v' hv' ≫ colimit.ι _ l =
        colimit.ι (towerMaps (resolveBase q) K) j := by
    intro C₀ C₁ q q' i j l v hv v' hv' hq
    have hvv : q.app (op l) ≫ v' ≫ v = q.app (op j) := by rw [← Category.assoc, hv', hv]
    rw [← Category.assoc]
    refine Eq.trans ?_ ((stageMap_ι K hq (v' ≫ v) hvv (𝟙 _) (Category.comp_id _)).trans ?_)
    · refine congrArg (· ≫ _) ?_
      ext d x
      exact Subtype.ext (mapsPrecomp_comp_apply S _ _ ((resolve k).map_comp _ _).symm d x.1)
    · refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
      ext d x
      refine Subtype.ext ?_
      show (mapsPrecomp S ((resolve k).map (𝟙 _))).app d x.1 = x.1
      rw [(resolve k).map_id, mapsPrecomp_id]
      rfl
  have : IsIso m := ⟨m', colimit.hom_ext fun j => by
      obtain ⟨i, v, hv⟩ := h j
      obtain ⟨l, v', hv'⟩ := h' i
      rw [reassoc_of% hm v hv, hm' v' hv', Category.comp_id]
      exact key v hv v' hv' hp,
    colimit.hom_ext fun j => by
      obtain ⟨i, v, hv⟩ := h' j
      obtain ⟨l, v', hv'⟩ := h i
      rw [reassoc_of% hm' v hv, hm v' hv', Category.comp_id]
      exact key v hv v' hv' hp'⟩
  rw [← e]
  exact (HigherCat.isWeakEquivalence_of_isIso m).comp hw

end Cofinal

section Powers

variable {A : Type u} [CommRing A] [Algebra k A]
  (ρ : ((tensorForms S).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A)

/-- What the resolution sends to zero in the algebra is a boundary. -/
theorem mem_zeroBoundaries_of_resolutionPoint_eq_zero (B : CommAlgCat.{u} k)
    (z : zeroCycles (resolutionObj k B).1) (h : resolutionPoint B z = 0) :
    z ∈ zeroBoundaries (resolutionObj k B).1 := by
  obtain ⟨c, -, hc⟩ := resolutionProj_exists_primitive _ z.1 h z.2.2
  refine ⟨(decompose (resolutionObj k B).1.obj.deg c 1).1,
    (decompose (resolutionObj k B).1.obj.deg c 1).2, ?_⟩
  rw [d_decompose, hc]
  exact decompose_of_mem_same _ (by simpa using z.2.1)

/-- Boundaries go to zero in the algebra. -/
theorem resolutionPoint_eq_zero_of_mem (B : CommAlgCat.{u} k)
    (z : zeroCycles (resolutionObj k B).1) (h : z ∈ zeroBoundaries (resolutionObj k B).1) :
    resolutionPoint B z = 0 := by
  obtain ⟨y, -, e⟩ := h
  exact (congrArg (resolutionProj (ofAlgebra k B)).hom.toAlgHom e).symm.trans
    (((resolutionProj (ofAlgebra k B)).hom.map_d y).trans rfl)

/-- `H₀` of the resolution is the algebra. -/
noncomputable def zeroHomologyEquiv (B : CommAlgCat.{u} k) :
    (resolutionObj k B).1.zeroHomology ≃ₐ[k] B :=
  AlgEquiv.ofBijective (Ideal.Quotient.liftₐ _ (resolutionPoint B)
      (resolutionPoint_eq_zero_of_mem B)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun b => ?_⟩
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroBoundaries _) c
      exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_zeroBoundaries_of_resolutionPoint_eq_zero B z hc)
    · obtain ⟨z, rfl⟩ := resolutionPoint_surjective B b
      exact ⟨Ideal.Quotient.mk _ z, rfl⟩

variable (D : CommAlgCat.{u} k) [IsNoetherianRing D] (J : Ideal D) (χ : D →ₐ[k] A)

/-- **The completion at an ideal.** For a tower of quotients of `D` by ideals cofinal among the
powers of `J`, which `χ` kills, the maps to `S` with class `χ` out of the resolutions have as
colimit those out of the resolution of `D`. -/
theorem isWeakEquivalence_desc_powers (hS : IsSemifree S)
    (hρ : ∀ x, ρ x = 0 → IsNilpotent x) (hχ : ∀ x ∈ J, χ x = 0)
    {C : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k} (p : (Functor.const ℕᵒᵖ).obj (ofAlgebra k D) ⟶ C)
    (hp : ∀ j : ℕ, Function.Surjective (p.app (op j)).hom.toAlgHom)
    (hker : ∀ j : ℕ, ∃ N, ∀ x ∈ J ^ N, (p.app (op j)).hom.toAlgHom x = 0)
    (hker' : ∀ N : ℕ, ∃ j : ℕ, ∀ x, (p.app (op j)).hom.toAlgHom x = 0 → x ∈ J ^ N) :
    HigherCat.IsWeakEquivalence (colimit.desc _ (towerMapsCocone (resolveBase p)
      (pointComponents ρ ((resolve k).obj (ofAlgebra k D)) (χ.comp (resolutionPoint D))))) := by
  classical
  let Z : CommDGAlgCat.{u} k := semifreeResolution (ofAlgebra k D)
  have hR : IsSemifree Z := isSemifree_semifreeResolution _
  have hA : ∀ i : ℤ, i < 0 → ∀ a ∈ Z.obj.deg i, a = 0 := fun i hi a ha => by
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
    exact G.eq_zero_of_neg hi ha
  have hH : ∀ q : ℤ, 0 < q → homogeneousCycles Z q ≤ homogeneousBoundaries Z q :=
    fun q hq a ha => by
      obtain ⟨c, -, hc⟩ := resolutionProj_exists_primitive (ofAlgebra k D) a
        (eq_zero_of_mem_degreeZeroDeg hq.ne'
          ((resolutionProj (ofAlgebra k D)).hom.map_mem ha.1)) ha.2
      refine ⟨(decompose Z.obj.deg c (q + 1)).1, (decompose Z.obj.deg c (q + 1)).2, ?_⟩
      rw [d_decompose, hc]
      exact decompose_of_mem_same _ (by simpa using ha.1)
  let e : Z.zeroHomology ≃ₐ[k] D := zeroHomologyEquiv D
  have : IsNoetherianRing Z.zeroHomology := isNoetherianRing_of_ringEquiv D e.symm.toRingEquiv
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  choose f hf using resolutionPoint_surjective D
  let l : List (zeroCycles Z) := s.toList.map f
  have hl : ∀ z ∈ l, resolutionPoint D z ∈ J := fun z hz => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
    rw [hf, ← hs]
    exact Submodule.subset_span (Finset.mem_toList.1 hg)
  let ν := resolutionStage hA hH l
  let q : ∀ n : ℕ, D →ₐ[k] ((koszulStage l).tower.obj (op n)).zeroHomology := fun n =>
    (mapZeroHomology ((koszulStage l).base.app (op n))).comp e.symm.toAlgHom
  let pK : (Functor.const ℕᵒᵖ).obj (ofAlgebra k D) ⟶
      resolutionIndex hA hH l ⋙ homologyTower (koszulStage l).tower :=
    { app := fun j => ofAlgebraMap (q (ν j.unop))
      naturality := fun i j g => by
        refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
        show mapZeroHomology ((koszulStage l).base.app _) (e.symm x) =
          mapZeroHomology ((koszulStage l).tower.map _)
            (mapZeroHomology ((koszulStage l).base.app _) (e.symm x))
        have hn := ((koszulStage l).base.naturality ((resolutionIndex hA hH l).map g)).symm.trans
          (Category.id_comp _)
        exact (congrArg (fun φ => mapZeroHomology φ (e.symm x)) hn).symm.trans
          (AlgHom.congr_fun (mapZeroHomology_comp _ _) (e.symm x)) }
  have hpK : ∀ j : ℕ, Function.Surjective (pK.app (op j)).hom.toAlgHom := fun j =>
    (surjective_mapZeroHomology_koszulStage hA l (ν j)).comp e.symm.surjective
  have hkerK : ∀ (j : ℕ) (x : D), (pK.app (op j)).hom.toAlgHom x = 0 ↔
      e.symm x ∈ Ideal.span {c | ∃ z ∈ l, toZeroHomology Z z ^ ν j = c} := fun j x => by
    rw [← ker_mapZeroHomology_koszulStage hA l (ν j)]
    rfl
  have hK₁ : ∀ j : ℕ, ∃ N, ∀ x ∈ J ^ N, (pK.app (op j)).hom.toAlgHom x = 0 := fun j => by
    let I : Ideal D := RingHom.ker (q (ν j))
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := J) (J := I) (by
      rw [← hs]
      refine Submodule.span_le.2 fun g hg => ⟨ν j, (hkerK j (g ^ ν j)).2 ?_⟩
      refine Ideal.subset_span ⟨f g, List.mem_map_of_mem (Finset.mem_toList.2 hg), ?_⟩
      rw [map_pow]
      refine congrArg (· ^ ν j) ?_
      refine e.injective ((hf g).trans (e.apply_symm_apply g).symm)) (IsNoetherian.noetherian J)
    exact ⟨N, fun x hx => hN hx⟩
  have hK₂ : ∀ N : ℕ, ∃ j : ℕ, ∀ x, (pK.app (op j)).hom.toAlgHom x = 0 → x ∈ J ^ N :=
    fun N => ⟨N, fun x hx => by
      have h : Ideal.span {c | ∃ z ∈ l, toZeroHomology Z z ^ ν N = c} ≤
          (J ^ N).comap e.toAlgHom := by
        refine Ideal.span_le.2 fun c hc => ?_
        obtain ⟨z, hz, rfl⟩ := hc
        show e _ ∈ J ^ N
        rw [map_pow]
        exact Ideal.pow_le_pow_right ((resolutionStage_strictMono hA hH l).le_apply)
          (Ideal.pow_mem_pow (hl z hz) _)
      have h' : e (e.symm x) ∈ J ^ N := h ((hkerK N x).1 hx)
      rwa [e.apply_symm_apply] at h'⟩
  have hfac : ∀ {C₀ C₁ : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k}
      (p₀ : (Functor.const ℕᵒᵖ).obj (ofAlgebra k D) ⟶ C₀)
      (p₁ : (Functor.const ℕᵒᵖ).obj (ofAlgebra k D) ⟶ C₁),
      (∀ j : ℕ, Function.Surjective (p₁.app (op j)).hom.toAlgHom) →
      (∀ j : ℕ, ∃ N, ∀ x ∈ J ^ N, (p₀.app (op j)).hom.toAlgHom x = 0) →
      (∀ N : ℕ, ∃ j : ℕ, ∀ x, (p₁.app (op j)).hom.toAlgHom x = 0 → x ∈ J ^ N) →
      ∀ j, ∃ i, ∃ v, p₁.app (op i) ≫ v = p₀.app (op j) := fun p₀ p₁ h₁ h₀ h₂ j => by
    obtain ⟨N, hN⟩ := h₀ j
    obtain ⟨i, hi⟩ := h₂ N
    exact ⟨i, exists_factor _ (h₁ i) _ fun x hx => hN x (hi x hx)⟩
  refine isWeakEquivalence_desc_of_cofinal _ hpK hp (hfac p pK hpK hker hK₂)
    (hfac pK p hp hK₁ hker') ?_
  let χ₀ : zeroCycles (ofAlgebra k D) →ₐ[k] A := χ.comp (zeroCycles (ofAlgebra k D)).val
  have hnil : ∀ {d : SimplexCategoryᵒᵖ} (t : Z ⟶ (tensorForms S).obj d),
      (mapsUnderFormsEquiv Z S d).symm t ∈ (pointComponents ρ Z (resolvedClass χ₀)).obj d →
      ∀ (θ : d ⟶ op ⦋0⦌), ∀ z ∈ l, IsNilpotentAt t θ z := fun t ht θ z hz =>
    isNilpotentAt_of_mem ρ hρ t ht θ (hχ _ (hl z hz))
  have hrlp := rlp_boundary_towerMaps (base := resolutionBase hA hH l)
    (C := pointComponents ρ Z (resolvedClass χ₀))
    (fun t ht j => exists_vertex_fill_resolutionTower hA hH l t (hnil t ht _) j)
    (fun {p j} s hs t ht hst => exists_fill_resolutionTower hA hH l s hs t hst
      ((⦋0⦌.const ⦋p + 1⦌ 0).op) (hnil t ht _))
    (colimit.isColimit _)
  refine isWeakEquivalence_desc_resolve ρ (resolutionBase hA hH l) (resolutionProj hA hH l) pK
    (fun j => ?_) hS (ofAlgebra_eq_zero_of_neg D)
    (fun j => ofAlgebra_eq_zero_of_neg _) (isSemifree_resolutionTower hA hH l hR)
    (fun j i hi a ha => ?_) (fun j => surjective_of_forall_mem _ (exists_resolutionProj_eq hA hH l j))
    (fun j => exists_kernel_primitive _ fun i a ha =>
      exists_primitive_resolutionProj hA hH l j i a ha)
    χ₀ (fun z hz => ?_) (HigherCat.isWeakEquivalence_of_rlp_monomorphisms
      (SSet.rlp_monomorphisms.symm ▸ hrlp))
  · obtain ⟨j⟩ := j
    have e₀ : (resolveProj k).app (ofAlgebra k D) = toHomologyAlgebra hA ≫ ofAlgebraMap e.toAlgHom := by
      refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
      show (DerivedGeometry.resolutionProj _).hom.toAlgHom a =
        (DerivedGeometry.resolutionProj _).hom.toAlgHom (decompose Z.obj.deg a 0).1
      exact ((map_decompose (DerivedGeometry.resolutionProj (ofAlgebra k D)) a 0).trans
        (decompose_of_mem_same _ (mem_degreeZeroDeg_zero _))).symm
    rw [e₀]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CellExtension.Factorization.incl_proj _)).trans ?_)
    refine (toHomologyAlgebra_naturality hA (koszulStage_eq_zero_of_neg hA l _) _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (toHomologyAlgebra hA ≫ ·)
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun c => ?_)))
    exact (congrArg (mapZeroHomology _) (e.symm_apply_apply c)).symm
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_resolutionTower hA hH l hR j)
    exact G.eq_zero_of_neg hi ha
  · obtain ⟨y, -, hy⟩ := hz
    have : z.1 = 0 := hy.symm.trans rfl
    show χ z.1 = 0
    rw [this, map_zero]

end Powers

end ReducedPoints
