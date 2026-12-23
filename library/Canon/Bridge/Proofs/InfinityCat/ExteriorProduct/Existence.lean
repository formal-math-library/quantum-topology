import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Pairs
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FactorizationHomology.OpenFamiliesSum
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Existence and uniqueness of exterior products

The objects of the bar construction of two monoidal functors together with a square on their
images and a tensor product of its entries are trivially fibred over the objects of the bar
construction.  So an exterior product exists, and any two are naturally equivalent.

## Main results

* `InfinityCat.exteriorSquares.trivialFibrations_fst`
* `InfinityCat.IsExteriorProduct.exists_exteriorProduct`
* `InfinityCat.eq_const_of_isInvertibleTransformation`
* `InfinityCat.areNaturallyEquivalent_of_comp_deltaUnderlying_ι`
* `InfinityCat.IsExteriorProduct.areNaturallyEquivalent`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed SSet

namespace InfinityCat

/-- An invertible transformation into the nerve of a category between two constant maps at an
object without other automorphisms than the identity is constant. -/
theorem eq_const_of_isInvertibleTransformation {D : Type u} [Category.{0} D] {K : SSet.{u}}
    {d : D} (hd : ∀ (g : d ⟶ d) [IsIso g], g = 𝟙 d) {H : K ⊗ Δ[1] ⟶ nerve D}
    (h₀ : ι₀ ≫ H = SSet.const (nerveEquiv.symm d)) (h₁ : ι₁ ≫ H = SSet.const (nerveEquiv.symm d))
    (hH : IsInvertibleTransformation H) : H = SSet.const (nerveEquiv.symm d) := by
  let o : ∀ n : ℕ, Fin 2 → (Δ[1] : SSet.{u}) _⦋n⦌ :=
    fun n i => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ i)
  let idd : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 d)
  have hdeg : ∀ (x : K _⦋1⦌), (SSet.const (nerveEquiv.symm d) : K ⟶ nerve D).app _ x = idd :=
    fun x => (congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (nerve D).map g.op _)
      (Subsingleton.elim _ (SimplexCategory.σ 0))).trans (nerve.σ₀_mk₀_eq d)
  have hvert : ∀ (x : K _⦋0⦌),
      (SSet.const (nerveEquiv.symm d) : K ⟶ nerve D).app _ x = nerveEquiv.symm d :=
    fun x => (congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => (nerve D).map g.op _)
      (Subsingleton.elim _ (𝟙 _))).trans (by simp; rfl)
  have hends : ∀ (i : Fin 2) (n : ℕ) (x : K _⦋n⦌),
      H.app _ (x, o n i) = (SSet.const (nerveEquiv.symm d) : K ⟶ nerve D).app _ x := fun i n x => by
    have e := fun (j : K ⟶ K ⊗ Δ[1]) (h : j ≫ H = SSet.const (nerveEquiv.symm d)) =>
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x
    fin_cases i
    · exact e ι₀ h₀
    · exact e ι₁ h₁
  have hcomp : ∀ k : K _⦋0⦌,
      H.app _ (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = idd := fun k => by
    have e : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) =
        H.app _ (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      rw [SSet.yonedaEquiv_comp]
      refine congrArg (H.app _) (Prod.ext ?_ rfl)
      exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map g.op k) (Subsingleton.elim _ _)
    rw [← e]
    obtain ⟨x, y, f, hf⟩ :=
      ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))
    have hiso : IsIso f := (isInvertibleEdge_nerve_mk_iff f).1 (hf ▸ hH k)
    have hx : (nerve D).δ 1 (ComposableArrows.mk₁ f) = nerveEquiv.symm d := by
      rw [← hf, e]
      refine (δ_naturality_apply H 1 _).symm.trans
        (Eq.trans (congrArg (H.app _) (Prod.ext ?_ ?_)) ((hends 0 0 k).trans (hvert k)))
      · exact δ_comp_σ_succ_apply 0 k
      · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    have hy : (nerve D).δ 0 (ComposableArrows.mk₁ f) = nerveEquiv.symm d := by
      rw [← hf, e]
      refine (δ_naturality_apply H 0 _).symm.trans
        (Eq.trans (congrArg (H.app _) (Prod.ext ?_ ?_)) ((hends 1 0 k).trans (hvert k)))
      · exact δ_comp_σ_self_apply 0 k
      · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    obtain rfl : x = d := congrArg (fun z : ComposableArrows D 0 => z.obj 0) hx
    obtain rfl : y = x := congrArg (fun z : ComposableArrows D 0 => z.obj 0) hy
    rw [hf, hd f]
  suffices h : (∀ v, H.app (op ⦋0⦌) v =
      (SSet.const (nerveEquiv.symm d) : K ⊗ Δ[1] ⟶ nerve D).app _ v) ∧
      ∀ e, H.app (op ⦋1⦌) e =
        (SSet.const (nerveEquiv.symm d) : K ⊗ Δ[1] ⟶ nerve D).app _ e by
    ext ⟨m⟩ σ
    induction m using SimplexCategory.rec with | _ n => ?_
    apply (CategoryTheory.Nerve.strictSegal D).spineInjective
    change (nerve D).spine n _ = (nerve D).spine n _
    refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [SSet.spine_vertex, SSet.spine_vertex]
      exact (NatTrans.naturality_apply (φ := H) _ σ).symm.trans ((h.1 _).trans
        (NatTrans.naturality_apply
          (φ := (SSet.const (nerveEquiv.symm d) : K ⊗ Δ[1] ⟶ nerve D)) _ σ))
    · rw [SSet.spine_arrow, SSet.spine_arrow]
      exact (NatTrans.naturality_apply (φ := H) _ σ).symm.trans ((h.2 _).trans
        (NatTrans.naturality_apply
          (φ := (SSet.const (nerveEquiv.symm d) : K ⊗ Δ[1] ⟶ nerve D)) _ σ))
  refine ⟨?_, ?_⟩
  · rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    exact (congrArg (fun t => H.app _ (k, t))
      (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl))).trans
      (hends i 0 k)
  · rintro ⟨x, t⟩
    refine Eq.trans ?_ (show idd = (SSet.const (nerveEquiv.symm d) : K ⊗ Δ[1] ⟶ nerve D).app _
      (x, t) from (hdeg x).symm.trans rfl)
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    rcases Fin.eq_zero_or_eq_succ (t.toOrderHom 1) with h1 | ⟨j, h1⟩
    · have ht : t = SimplexCategory.const _ _ 0 := SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => by
          have := t.toOrderHom.monotone (Fin.le_last i)
          rw [show Fin.last 1 = 1 from rfl, h1] at this
          exact le_antisymm this (Fin.zero_le _)))
      rw [ht]
      exact (hends 0 1 x).trans (hdeg x)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rcases Fin.eq_zero_or_eq_succ (t.toOrderHom 0) with h0 | ⟨j, h0⟩
      · have ht : t = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i
          exacts [h0, h1]))
        rw [ht]
        -- the edge is a composite of a constant one and a component
        let z : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
          (K.σ 1 x, stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
        have d₂ : (nerve D).δ 2 (H.app _ z) = idd := by
          rw [← δ_naturality_apply]
          refine (congrArg (H.app _) (Prod.ext ?_ ?_)).trans ((hends 0 1 x).trans (hdeg x))
          · exact δ_comp_σ_succ_apply 1 x
          · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun i => ?_)))
            fin_cases i <;> rfl
        have d₀ : (nerve D).δ 0 (H.app _ z) = idd := by
          rw [← δ_naturality_apply]
          refine (congrArg (H.app _) (Prod.ext ?_ ?_)).trans (hcomp (K.δ 0 x))
          · exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl x
          · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun i => ?_)))
            fin_cases i <;> rfl
        have d₁ : (nerve D).δ 1 (H.app _ z) =
            H.app _ (x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
          rw [← δ_naturality_apply]
          refine congrArg (H.app _) (Prod.ext ?_ ?_)
          · exact δ_comp_σ_self_apply 1 x
          · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun i => ?_)))
            fin_cases i <;> rfl
        obtain ⟨a, b, c, v, w, hz⟩ := ComposableArrows.mk₂_surjective (H.app _ z)
        rw [hz, nerve.δ₂_mk₂_eq] at d₂
        rw [hz, nerve.δ₀_mk₂_eq] at d₀
        rw [← d₁, hz, nerve.δ₁_mk₂_eq]
        obtain rfl : a = d := congrArg (fun q : ComposableArrows D 1 => q.obj 0) d₂
        obtain rfl : b = a := congrArg (fun q : ComposableArrows D 1 => q.obj 1) d₂
        obtain rfl : c = b := congrArg (fun q : ComposableArrows D 1 => q.obj 1) d₀
        have hv : v = 𝟙 _ := by
          exact (Functor.congr_hom d₂ (homOfLE (Fin.zero_le 1))).trans
            ((Category.id_comp _).trans (Category.id_comp _))
        have hw : w = 𝟙 _ := by
          exact (Functor.congr_hom d₀ (homOfLE (Fin.zero_le 1))).trans
            ((Category.id_comp _).trans (Category.id_comp _))
        rw [hv, hw, Category.id_comp]
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        have ht : t = SimplexCategory.const _ _ 1 := SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i => by
            fin_cases i
            exacts [h0, h1]))
        rw [ht]
        exact (hends 1 1 x).trans (hdeg x)

namespace NDelta

/-- The outer arrows start at the interval with two further vertices. -/
theorem outerArrow_arrowEnd_zero :
    outerArrow.{u} ≫ arrowEnd _ 0 = addMarkedFirst.{u} ≫ addMarked.{u} := by
  rw [outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₀_nerveHomotopy _).trans rfl

/-- The outer arrows end at the corolla. -/
theorem outerArrow_arrowEnd_one :
    outerArrow.{u} ≫ arrowEnd _ 1 = SSet.const (corolla 1) := by
  rw [outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₁_nerveHomotopy _).trans (nerveMap_const (op (DeltaN.corolla.{u} 1)))

end NDelta

namespace exteriorSquares

variable {A B C E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- The pairs of sides inside the pairs of edges. -/
noncomputable abbrev pairsToArrows (qE : E ⟶ NDelta.{u} 1) :
    pairs qE ⟶ (ihom (Δ[1] : SSet.{u})).obj E ⊗ (ihom (Δ[1] : SSet.{u})).obj E :=
  CartesianMonoidalCategory.lift (pullback.fst _ _ ≫ (rightSelfTensored qE).ι)
    (pullback.snd _ _ ≫ (selfTensored qE).ι)

/-- A pair of sides is given by its two edges. -/
theorem pairs_hom_ext {K : SSet.{u}} {a b : K ⟶ pairs qE}
    (h : a ≫ pairsToArrows qE = b ≫ pairsToArrows qE) : a = b := by
  refine pullback.hom_ext ?_ ?_
  · rw [← cancel_mono (rightSelfTensored qE).ι]
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h
  · rw [← cancel_mono (selfTensored qE).ι]
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h

/-- The sides of a square are the pair of its sides. -/
theorem sides_eq (hE : IsCoCartesianFibration qE) :
    sides qE = pullback.snd _ _ ≫ toPairs hE ≫ pairsToArrows qE := by
  refine congrArg ((pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫ ·)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [pairsToArrows, Category.assoc, lift_fst]
    exact ((pullback.lift_fst_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)).symm
  · simp only [pairsToArrows, Category.assoc, lift_snd]
    exact (pullback.lift_snd_assoc _ _ _ _).symm

/-- A square has a tensor product of its entries, unique up to a contractible choice. -/
theorem trivialFibrations_snd (hE : IsCoCartesianFibration qE) :
    trivialFibrations (pullback.snd _ _ : exteriorSquares qE ⟶
      (rightSelfTensored (selfTensored.toBase qE) : SSet.{u})) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hc := pullback.condition (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (g := CartesianMonoidalCategory.lift
      (rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow))
  have h₁ := congrArg (fun g => a ≫ g ≫ fst _ _) hc
  have h₂ := congrArg (fun g => a ≫ g ≫ snd _ _) hc
  simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
  obtain ⟨k, hk, hkp, hk₀, hkc⟩ := hE.exists_edges i
    (b ≫ rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow)
    (b ≫ rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
    (a ≫ pullback.fst _ _ ≫ (coCartesianArrows qE).ι)
    (by
      simp only [Category.assoc, selfTensored.source_comp, NDelta.outerArrow_arrowEnd_zero]
      rw [← Category.assoc (rightSelfTensored.source _), rightSelfTensored.source_comp,
        Category.assoc])
    (by simp only [Category.assoc]; rw [h₂, reassoc_of% sq.w])
    (by simp only [Category.assoc]; rw [h₁, reassoc_of% sq.w])
    (fun x => (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst _ _ : exteriorSquares qE ⟶ _).app _ (a.app _ x)).2)
  have hle : Subcomplex.range k ≤ coCartesianArrows qE := range_le_fullSubcomplex k hkc
  refine ⟨⟨⟨pullback.lift (Subcomplex.lift k hle) b ?_, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, comp_lift, comp_lift, hkp, hk₀]
  · refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows qE).ι, Category.assoc, Category.assoc,
        pullback.lift_fst_assoc, Subcomplex.lift_ι, hk, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, sq.w]
  · exact pullback.lift_snd _ _ _

/-- The value of a square lies over the corolla. -/
theorem value_qE (qE : E ⟶ NDelta.{u} 1) : value qE ≫ qE = SSet.const (NDelta.corolla 1) := by
  have h : pullback.fst _ _ ≫ (coCartesianArrows qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫
        rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow := by
    have := (pullback.condition : pullback.fst _ _ ≫ _ = (pullback.snd _ _ :
      exteriorSquares qE ⟶ _) ≫ _) =≫ snd _ _
    simpa only [Category.assoc, lift_snd] using this
  rw [value, Category.assoc, Category.assoc, ← map_arrowEnd, reassoc_of% h,
    NDelta.outerArrow_arrowEnd_one, comp_const, comp_const]

variable {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- The images of an object of the bar construction are a pair of sides. -/
theorem exists_barPairs (hhB : IsMonoidalFunctor qB qE hB) (hhC : IsMonoidalFunctor qC qE hC)
    (hfg : f ≫ hB = g ≫ hC) :
    ∃ b : functorBar qB qC f g ⟶ pairs qE,
      b ≫ pairsToArrows qE = functorBar.sides qB qC f g hB hC := by
  let k₁ : functorBar qB qC f g ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    pullback.fst _ _ ≫ rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB
  let k₂ : functorBar qB qC f g ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC
  have he₁ : k₁ ≫ arrowEnd E 1 = pullback.fst _ _ ≫ pullback.fst _ _ ≫ f ≫ hB := by
    simp only [k₁, rightModuleOfFunctor.arrow, Category.assoc, map_arrowEnd]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (pullback.condition_assoc (g := rightSelfTensored.toOperad qB) hB).symm
  have he₂ : k₂ ≫ arrowEnd E 1 = pullback.snd _ _ ≫ pullback.fst _ _ ≫ g ≫ hC := by
    simp only [k₂, leftModuleOfFunctor.arrow, Category.assoc, map_arrowEnd]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (pullback.condition_assoc (g := selfTensored.toOperad qC) hC).symm
  have hr₁ : Subcomplex.range k₁ ≤ rightSelfTensored qE := by
    refine rightSelfTensored.range_le k₁ ?_ fun y => ?_
    · rw [← Category.assoc k₁ (arrowEnd E 1), he₁]
      simp only [k₁, rightModuleOfFunctor.arrow, Category.assoc, ← Functor.map_comp, hhB.1,
        rightSelfTensored.ι_map]
      exact congrArg (pullback.fst _ _ ≫ ·)
        (pullback.condition_assoc (g := rightSelfTensored.toOperad qB)
          (qB ≫ NDelta.markedFirstArrow)).symm
    · simp only [k₁, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hhB.2 _ (rightSelfTensored.isCoCartesianEdge_vertex _)
  have hr₂ : Subcomplex.range k₂ ≤ selfTensored qE := by
    refine selfTensored.range_le k₂ ?_ fun y => ?_
    · rw [← Category.assoc k₂ (arrowEnd E 1), he₂]
      simp only [k₂, leftModuleOfFunctor.arrow, Category.assoc, ← Functor.map_comp, hhC.1,
        selfTensored.ι_map]
      exact congrArg (pullback.snd _ _ ≫ ·)
        (pullback.condition_assoc (g := selfTensored.toOperad qC)
          (qC ≫ NDelta.markedArrow)).symm
    · simp only [k₂, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hhC.2 _ (selfTensored.isCoCartesianEdge_vertex _)
  have hw : Subcomplex.lift k₁ hr₁ ≫ rightSelfTensored.toOperad qE =
      Subcomplex.lift k₂ hr₂ ≫ selfTensored.toOperad qE := by
    rw [rightSelfTensored.toOperad, selfTensored.toOperad, ← Category.assoc, Subcomplex.lift_ι,
      he₁, ← Category.assoc (Subcomplex.lift k₂ hr₂), Subcomplex.lift_ι, he₂, hfg]
    exact pullback.condition_assoc (f := rightModuleOfFunctor.toAlgebra qB f)
      (g := leftModuleOfFunctor.toAlgebra qC g) (g ≫ hC)
  refine ⟨pullback.lift _ _ hw, ?_⟩
  rw [comp_lift, pullback.lift_fst_assoc, Subcomplex.lift_ι, pullback.lift_snd_assoc,
    Subcomplex.lift_ι]
  rfl

/-- The objects of the bar construction with a square on their images are trivially fibred over
the objects of the bar construction. -/
theorem trivialFibrations_fst (hE : IsDeltaMonoidal 1 qE) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC) :
    trivialFibrations (pullback.fst (functorBar.sides qB qC f g hB hC) (sides qE)) := by
  have hc := hE.isCoCartesianFibration
  obtain ⟨β, hβ⟩ := exists_barPairs hhB hhC hfg
  have ht : trivialFibrations ((pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫ toPairs hc) :=
    trivialFibrations_comp (trivialFibrations_snd hc) (rlp_toPairs hE)
  intro A K i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := ht i hi
  have sq' : CommSq (a ≫ pullback.snd _ _) i
      ((pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫ toPairs hc) (b ≫ β) := ⟨by
    refine pairs_hom_ext ?_
    simp only [Category.assoc, ← sides_eq hc, hβ]
    rw [← pullback.condition, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨pullback.lift b sq'.lift ?_, ?_, pullback.lift_fst _ _ _⟩⟩⟩
  · refine (congrArg (b ≫ ·) hβ.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pairsToArrows qE) sq'.fac_right.symm).trans ?_))
    simp only [Category.assoc, sides_eq hc]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, sq.w]
    · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]

end exteriorSquares

namespace IsExteriorProduct

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- An exterior product exists. -/
theorem exists_exteriorProduct (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC) :
    ∃ P, IsExteriorProduct qB qC qE f g hB hC p P := by
  have ht := exteriorSquares.trivialFibrations_fst hE hhB hhC hfg
  let v : functorBar qB qC f g ⟶ E :=
    trivialFibrationSection ht ≫ pullback.snd _ _ ≫ exteriorSquares.value qE
  have hv : v ≫ qE = SSet.const (NDelta.corolla 1) := by
    simp only [v, Category.assoc, exteriorSquares.value_qE, comp_const]
  refine ⟨Subcomplex.lift v (range_le_fibre qE _ v hv), hf, hg, hhB, hhC, hfg, ?_⟩
  rw [Subcomplex.lift_ι]
  have h := ((areNaturallyEquivalent_of_comp_eq ht
    (f := pullback.fst _ _ ≫ trivialFibrationSection ht) (g := 𝟙 _)
    (by rw [Category.assoc, trivialFibrationSection_comp, Category.comp_id,
      Category.id_comp])).comp_right (pullback.snd _ _ ≫ exteriorSquares.value qE))
  simpa only [Category.assoc, Category.id_comp] using h

/-- Two exterior products have naturally equivalent composites into the total space. -/
theorem areNaturallyEquivalent_comp_ι (hE : IsDeltaMonoidal 1 qE)
    {P P' : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    (hP' : IsExteriorProduct qB qC qE f g hB hC p P') :
    AreNaturallyEquivalent (P ≫ (deltaUnderlying 1 qE).ι) (P' ≫ (deltaUnderlying 1 qE).ι) := by
  obtain ⟨-, -, hhB, hhC, hfg, h⟩ := hP
  have ht := exteriorSquares.trivialFibrations_fst hE hhB hhC hfg
  have : Quasicategory E :=
    have := hE.isCoCartesianFibration.1
    have := quasicategory_nDelta_one.{u}
    quasicategory_of_innerFibration qE
  have := (h.trans hP'.2.2.2.2.2.symm).comp_left (trivialFibrationSection ht)
  simpa only [trivialFibrationSection_comp_assoc] using this

end IsExteriorProduct

/-- Maps into the underlying infinity-category with naturally equivalent composites into the total
space are naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_deltaUnderlying_ι {K E : SSet.{u}}
    {qE : E ⟶ NDelta.{u} 1} (hE : IsDeltaMonoidal 1 qE)
    {P P' : K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (h : AreNaturallyEquivalent (P ≫ (deltaUnderlying 1 qE).ι) (P' ≫ (deltaUnderlying 1 qE).ι)) :
    AreNaturallyEquivalent P P' := by
  have := hE.isCoCartesianFibration.1
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine areNaturallyEquivalent_fibre H h₀ h₁
    (eq_const_of_isInvertibleTransformation (d := op (DeltaN.corolla.{u} 1)) ?_ ?_ ?_ ?_) hH
  · intro g _
    refine Quiver.Hom.unop_inj (funext fun k => ?_)
    have : IsIso (g.unop k) :=
      ⟨(inv g.unop) k, congrFun (IsIso.hom_inv_id g.unop) k, congrFun (IsIso.inv_hom_id g.unop) k⟩
    exact SimplexCategory.eq_id_of_isIso _
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ qE) h₀)).trans
      ((Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (fibre_ι_comp _ _)).trans
        (comp_const _ _)))
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ qE) h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (P' ≫ ·) (fibre_ι_comp _ _)).trans
        (comp_const _ _)))
  · intro k
    refine isInvertibleEdge_of_edge_eq ?_ ((hH k).map qE)
    exact ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)).symm

/-- Any two exterior products are naturally equivalent. -/
theorem IsExteriorProduct.areNaturallyEquivalent {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
    {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E} (hE : IsDeltaMonoidal 1 qE)
    {P P' : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    (hP' : IsExteriorProduct qB qC qE f g hB hC p P') : AreNaturallyEquivalent P P' :=
  areNaturallyEquivalent_of_comp_deltaUnderlying_ι hE (hP.areNaturallyEquivalent_comp_ι hE hP')

end InfinityCat
