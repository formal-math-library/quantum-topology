/-
Lifts of sheaves on loci to products of deformed diagrams.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedProduct
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.LiftedSubquotient
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientOperations

/-!
# Lifts of sheaves on loci to products of deformed diagrams

Let data on a product of two deformed diagrams be trivialised on every open, and let a family of
ideals there cut out a deformed locus with equal parameters which is flat and has as special fibre
a locus in the product of the varieties.  Restricted to the
deformed locus the data give a sheaf on which the two parameters agree, which maps onto the direct
image of the restriction of the reduced data, with kernel the multiples of the parameter, and on
which only these are killed by it: a flat lift.

## Main definitions and results

* `CautisKamnitzer.deformedRestrict`: the data restricted to the deformed locus.
* `CautisKamnitzer.pullback_deformedRestrict`: setting the parameters to zero.
* `CautisKamnitzer.deformedRestrictImage`, `CautisKamnitzer.surjective_deformedRestrictImage`,
  `CautisKamnitzer.exists_map_eq_of_deformedRestrictImage_eq_zero`
* `CautisKamnitzer.smulExact_tot_deformedRestrict`, `CautisKamnitzer.productEps_smul_eq`
-/

noncomputable section

open CategoryTheory DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

variable {N a b : ℕ} (ha : a < N) (hb : b < N) (c : Fin a → ℂ) (c' : Fin b → ℂ) (d : ℤ)
  (w : Fin 2 → ℤ) {ι : Type}

/-- The product of the two deformations. -/
abbrev deformedPair : GradedRingDiagram (ChartSet a × ChartSet b) :=
  (chartDeformation ha c d w).prod (chartDeformation hb c' d w)

/-- The product of the two varieties. -/
abbrev chartPair : GradedRingDiagram (ChartSet a × ChartSet b) :=
  (chartDiagram ha.le d w).prod (chartDiagram hb.le d w)

/-- The morphism setting both parameters to zero. -/
abbrev deformedPairIncl : Map (chartPair ha hb d w) (deformedPair ha hb c c' d w) :=
  Map.prodMap (chartDeformationIncl ha c d w) (chartDeformationIncl hb c' d w)

/-- Data of the first factor reduce to those of the first variety. -/
theorem pullback_fst_deformedPairIncl (S : (chartDeformation ha c d w).Subquotient ι) :
    (S.pullbackSpan (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w))).pullbackSpan
        (deformedPairIncl ha hb c c' d w) =
      (S.pullbackSpan (chartDeformationIncl ha c d w)).pullbackSpan
        (Map.fst (chartDiagram ha.le d w) (chartDiagram hb.le d w)) :=
  ((Subquotient.pullback_pullback _ _ S).trans (congrArg (fun f => S.pullbackSpan f)
    (Map.prodMap_comp_fst _ _))).trans (Subquotient.pullback_pullback _ _ S).symm

/-- Data of the second factor reduce to those of the second variety. -/
theorem pullback_snd_deformedPairIncl (S : (chartDeformation hb c' d w).Subquotient ι) :
    (S.pullbackSpan (Map.snd (chartDeformation ha c d w) (chartDeformation hb c' d w))).pullbackSpan
        (deformedPairIncl ha hb c c' d w) =
      (S.pullbackSpan (chartDeformationIncl hb c' d w)).pullbackSpan
        (Map.snd (chartDiagram ha.le d w) (chartDiagram hb.le d w)) :=
  ((Subquotient.pullback_pullback _ _ S).trans (congrArg (fun f => S.pullbackSpan f)
    (Map.prodMap_comp_snd _ _))).trans (Subquotient.pullback_pullback _ _ S).symm

/-- The structure sheaf is trivialised on every open. -/
theorem exists_isTrivialisedBy_deformedPairUnit (U : ChartSet a × ChartSet b) :
    ∃ g φ η, (Subquotient.unit (deformedPair ha hb c c' d w)).IsTrivialisedBy U g φ η :=
  ⟨_, _, _, Subquotient.isTrivialisedBy_unit U⟩

/-- Setting the parameters to zero on the structure sheaf. -/
theorem pullback_deformedPairUnit :
    (Subquotient.unit (deformedPair ha hb c c' d w)).pullbackSpan
        (deformedPairIncl ha hb c c' d w) =
      Subquotient.unit (chartPair ha hb d w) := by
  refine Subquotient.eq_of_num_den rfl (fun U => eq_top_iff.2 fun v _ => ?_) fun U =>
    le_antisymm (Submodule.span_le.2 ?_) bot_le
  · rw [show v = v PUnit.unit • fun _ => 1 from funext fun _ => (mul_one _).symm]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun _ => 1, Submodule.mem_top, funext fun _ => map_one _⟩)
  · rintro _ ⟨v, hv, rfl⟩
    rw [show v = 0 from (Submodule.mem_bot _).1 hv]
    exact (Submodule.mem_bot _).2 (funext fun _ => map_zero _)

/-- The parameter of the first factor, as a function on the product of the deformations. -/
abbrev productEps (U : ChartSet a × ChartSet b) : (deformedPair ha hb c c' d w).ring U :=
  epsLeft (chartOverlap ha.le U.1) (chartOverlap hb.le U.2)

/-- The parameter of the second factor. -/
abbrev productEps' (U : ChartSet a × ChartSet b) : (deformedPair ha hb c c' d w).ring U :=
  epsRight (chartOverlap ha.le U.1) (chartOverlap hb.le U.2)

/-- Setting both parameters to zero on functions. -/
abbrev productReduce (U : ChartSet a × ChartSet b) :
    (deformedPair ha hb c c' d w).ring U →ₐ[ℂ] (chartPair ha hb d w).ring U :=
  reduceBoth (chartOverlap ha.le U.1) (chartOverlap hb.le U.2)

/-- The product of the inclusions sets both parameters to zero. -/
theorem prodMap_incl_app_eq_productReduce (U : ChartSet a × ChartSet b)
    (x : (deformedPair ha hb c c' d w).ring U) :
    (deformedPairIncl ha hb c c' d w).app U x = productReduce ha hb c c' d w U x :=
  (congrArg ((deformedPairIncl ha hb c c' d w).app U)
      ((deformedPair ha hb c c' d w).res_self U x)).symm.trans
    (deformedProductImage_app ha hb c c' d w U x)

/-- **The data restricted to the deformed locus.** -/
def deformedRestrict (T : (deformedPair ha hb c c' d w).Subquotient ι)
    (J : ∀ U, Ideal ((deformedPair ha hb c c' d w).ring U))
    (hres : ∀ (U V : ChartSet a × ChartSet b) (h : U ≤ V)
      (x : (deformedPair ha hb c c' d w).ring U),
      x ∈ J U →
      GradedRingDiagram.res (deformedPair ha hb c c' d w) h x ∈ J V) :
    (deformedPair ha hb c c' d w).Subquotient ι :=
  GradedRingDiagram.Subquotient.restrictTo
    (X := deformedPair ha hb c c' d w)
    T J fun {U V} h x hx => hres U V h x hx

/-- The parameter raises weights by `-d`. -/
theorem productEps_mem_piece (U : ChartSet a × ChartSet b) {j j' : ℤ} (hj : j' + -d = j) :
    productEps ha hb c c' d w U ∈ (deformedPair ha hb c c' d w).piece U (j - j') := by
  rw [show j - j' = -d by omega]
  exact epsLeft_mem_piece ha hb c c' d w U

variable (T : (deformedPair ha hb c c' d w).Subquotient ι)
  (J : ∀ U, Ideal ((deformedPair ha hb c c' d w).ring U))
  (hres : ∀ (U V : ChartSet a × ChartSet b) (h : U ≤ V)
      (x : (deformedPair ha hb c c' d w).ring U),
    x ∈ J U →
    GradedRingDiagram.res (deformedPair ha hb c c' d w) h x ∈ J V)
  {T₀ : (chartPair ha hb d w).Subquotient ι}
  {Rel₀ : ChainRelation N a N b}
  (hT : GradedRingDiagram.Subquotient.pullbackSpan (deformedPairIncl ha hb c c' d w) T = T₀)
  (hI : ∀ U, (J U).map (productReduce ha hb c c' d w U) = locusIdeal ha.le hb.le Rel₀ U)

include hT hI in
/-- **Setting the parameters to zero gives the data on the locus.** -/
theorem pullback_deformedRestrict :
    (deformedRestrict ha hb c c' d w T J hres).pullbackSpan (deformedPairIncl ha hb c c' d w) =
      restrictToLocus d w ha.le hb.le Rel₀ T₀ :=
  (Subquotient.restrictTo_pullback (deformedPairIncl ha hb c c' d w) T J
      fun h x hx => hres _ _ h x hx).trans (by
    rw [hT]
    refine Subquotient.restrictTo_congr T₀ fun U => ?_
    refine Eq.trans ?_ (hI U)
    exact congrArg (fun f => Ideal.map f (J U)) (RingHom.ext fun x =>
      prodMap_incl_app_eq_productReduce ha hb c c' d w U x))

include hT hI in
/-- The weights of the basis vectors agree. -/
theorem exp_deformedRestrict (i : ι) :
    (restrictToLocus d w ha.le hb.le Rel₀ T₀).exp i =
      (deformedRestrict ha hb c c' d w T J hres).exp i :=
  congrFun (congrArg Subquotient.exp
    (pullback_deformedRestrict ha hb c c' d w T J hres hT hI).symm) i

include hT hI in
/-- Setting the parameters to zero keeps sections. -/
theorem comp_mem_num_restrictToLocus (U : ChartSet a × ChartSet b)
    (v : ι → (deformedPair ha hb c c' d w).ring U)
    (hv : v ∈ (deformedRestrict ha hb c c' d w T J hres).num U) :
    (deformedProductImage ha hb c c' d w).app U ∘ v ∈
      (restrictToLocus d w ha.le hb.le Rel₀ T₀).num U := by
  rw [← pullback_deformedRestrict ha hb c c' d w T J hres hT hI]
  exact Submodule.subset_span ⟨v, hv, funext fun i =>
    (prodMap_incl_app_eq_productReduce ha hb c c' d w U (v i)).trans
      (deformedProductImage_app ha hb c c' d w U (v i)).symm⟩

include hT hI in
/-- Setting the parameters to zero keeps the sections set to zero. -/
theorem comp_mem_den_restrictToLocus (U : ChartSet a × ChartSet b)
    (v : ι → (deformedPair ha hb c c' d w).ring U)
    (hv : v ∈ (deformedRestrict ha hb c c' d w T J hres).den U) :
    (deformedProductImage ha hb c c' d w).app U ∘ v ∈
      (restrictToLocus d w ha.le hb.le Rel₀ T₀).den U := by
  rw [← pullback_deformedRestrict ha hb c c' d w T J hres hT hI]
  exact Submodule.subset_span ⟨v, hv, funext fun i =>
    (prodMap_incl_app_eq_productReduce ha hb c c' d w U (v i)).trans
      (deformedProductImage_app ha hb c c' d w U (v i)).symm⟩

/-- **The map onto the direct image of the sheaf on the locus.** -/
def deformedRestrictImage :
    (deformedRestrict ha hb c c' d w T J hres).toModule ⟶
      (deformedProductImage ha hb c c' d w).directImage.obj
        (restrictToLocus d w ha.le hb.le Rel₀ T₀).toModule :=
  Subquotient.imageHom (deformedProductImage ha hb c c' d w) _ _
    (exp_deformedRestrict ha hb c c' d w T J hres hT hI)
    (comp_mem_num_restrictToLocus ha hb c c' d w T J hres hT hI)
    (comp_mem_den_restrictToLocus ha hb c c' d w T J hres hT hI)

variable [Fintype ι] (htriv : ∀ U, ∃ g φ η, T.IsTrivialisedBy U g φ η)
  (hcomp : ∀ U, HasComponents (J U)) (hdiff : ∀ U, productEps ha hb c c' d w U -
    productEps' ha hb c c' d w U ∈ J U)

include htriv hcomp hT hI in
/-- Generators of the lifted data and of those on the locus. -/
theorem exists_isCyclicBy_deformedRestrict (U : ChartSet a × ChartSet b) :
    ∃ g φ η, (deformedRestrict ha hb c c' d w T J hres).IsCyclicBy U g φ η (J U) ∧
      (restrictToLocus d w ha.le hb.le Rel₀ T₀).IsCyclicBy U
        ((deformedProductImage ha hb c c' d w).app U ∘ g)
        ((deformedProductImage ha hb c c' d w).app U ∘ φ) η
        ((J U).map ((deformedProductImage ha hb c c' d w).app U).toRingHom) := by
  obtain ⟨g, φ, η, h⟩ := htriv U
  have hc : (deformedRestrict ha hb c c' d w T J hres).IsCyclicBy U g φ η (J U) :=
    h.isCyclicBy_restrictTo J (fun h x hx => hres _ _ h x hx) (hcomp U)
  refine ⟨g, φ, η, hc, ?_⟩
  have h' := hc.pullback (deformedPairIncl ha hb c c' d w) (V := U)
  rw [pullback_deformedRestrict ha hb c c' d w T J hres hT hI] at h'
  have e : ⇑((deformedProductImage ha hb c c' d w).app U) =
      ⇑((deformedPairIncl ha hb c c' d w).app U) := funext fun x =>
    (deformedProductImage_app ha hb c c' d w U x).trans
      (prodMap_incl_app_eq_productReduce ha hb c c' d w U x).symm
  rwa [show ((deformedProductImage ha hb c c' d w).app U).toRingHom =
    ((deformedPairIncl ha hb c c' d w).app U).toRingHom from RingHom.ext (congrFun e), e]

include htriv hcomp in
/-- **It is onto.** -/
theorem surjective_deformedRestrictImage (B : (deformedPair ha hb c c' d w).Site) :
    Function.Surjective ((deformedRestrictImage ha hb c c' d w T J hres hT hI).hom.app B) := by
  obtain ⟨g, φ, η, h, h₀⟩ :=
    exists_isCyclicBy_deformedRestrict ha hb c c' d w T J hres hT hI htriv hcomp B.pos
  exact Subquotient.surjective_imageHom _ _ _ _ _ h h₀
    (surjective_deformedProductImage ha hb c c' d w B.pos) B.wt

include htriv hcomp hdiff in
/-- **It kills only the multiples of the parameter.** -/
theorem exists_map_eq_of_deformedRestrictImage_eq_zero (U : ChartSet a × ChartSet b) {j j' : ℤ}
    (hj : j' + -d = j)
    (x : (deformedRestrict ha hb c c' d w T J hres).toModule.obj.obj
      (⟨U, j⟩ : (deformedPair ha hb c c' d w).Site))
    (hx : (deformedRestrictImage ha hb c c' d w T J hres hT hI).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedRestrict ha hb c c' d w T J hres).toModule.obj.map
      (Site.homMk (w := j') (A := (⟨U, j⟩ : (deformedPair ha hb c c' d w).Site)) le_rfl
        (productEps_mem_piece ha hb c c' d w U hj)) y = x := by
  obtain ⟨g, φ, η, h, h₀⟩ :=
    exists_isCyclicBy_deformedRestrict ha hb c c' d w T J hres hT hI htriv hcomp U
  refine Subquotient.exists_map_eq_of_imageHom_eq_zero _ _ _ _ _ h h₀
    (epsLeft_mem_piece ha hb c c' d w U) (fun y hy => ?_) hj x hx
  have e : ((deformedProductImage ha hb c c' d w).app U).toRingHom =
      (reduceBoth (chartOverlap ha.le U.1) (chartOverlap hb.le U.2)).toRingHom :=
    RingHom.ext fun x => deformedProductImage_app ha hb c c' d w U x
  refine exists_sub_epsLeft_mul_mem (J := J U) (hdiff U) ?_
  rw [← deformedProductImage_app ha hb c c' d w U y]
  exact (congrArg (fun f => Ideal.map f (J U)) e) ▸ hy

include htriv hcomp hT hI in
/-- **Flatness**: on the lifted sheaf only the multiples of the parameter are killed by it. -/
theorem smulExact_tot_deformedRestrict
    (hflat : ∀ U g, productEps ha hb c c' d w U * g ∈ J U →
      g ∈ J U ⊔ Ideal.span {productEps ha hb c c' d w U})
    (U : ChartSet a × ChartSet b) :
    Function.Exact
      (fun z : Tot (deformedRestrict ha hb c c' d w T J hres).toModule U =>
        productEps ha hb c c' d w U • z)
      fun z => productEps ha hb c c' d w U • z := by
  obtain ⟨g, φ, η, h, -⟩ :=
    exists_isCyclicBy_deformedRestrict ha hb c c' d w T J hres hT hI htriv hcomp U
  have haa : productEps ha hb c c' d w U * productEps ha hb c c' d w U ∈ J U :=
    (show productEps ha hb c c' d w U * productEps ha hb c c' d w U = 0 from epsLeft_mul_self) ▸
      zero_mem _
  refine h.smulExact_tot haa fun x hx => ?_
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (hflat U x hx)
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  exact ⟨y, by rw [← e, mul_comm y, add_sub_cancel_right]; exact hu⟩

include htriv hcomp hdiff hT hI in
/-- **The two parameters act alike.** -/
theorem productEps_smul_eq (U : ChartSet a × ChartSet b)
    (z : Tot (deformedRestrict ha hb c c' d w T J hres).toModule U) :
    productEps ha hb c c' d w U • z = productEps' ha hb c c' d w U • z := by
  obtain ⟨g, φ, η, h, -⟩ :=
    exists_isCyclicBy_deformedRestrict ha hb c c' d w T J hres hT hI htriv hcomp U
  refine h.totEquiv.injective ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (h.totEquiv z)
  rw [map_smul, map_smul, ← hx, Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    ← map_mul, ← map_mul, Ideal.Quotient.eq, ← sub_mul]
  exact Ideal.mul_mem_right _ _ (hdiff U)

end CautisKamnitzer

end
