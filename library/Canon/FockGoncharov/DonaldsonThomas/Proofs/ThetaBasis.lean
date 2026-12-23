import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricRunExists
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Bases
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.GroupClause
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Thrice.Monomial
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Tropical
import Canon.FockGoncharov.DonaldsonThomas.Statements
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Existence
import Canon.Lemmas.GarsideBaxter.FrozenEntries

/-!
# Theta bases of the moduli space of framed `PGL_m` local systems: the proof

The bases of theta functions come from a cluster Donaldson–Thomas transformation of the inner
block alone; the group acts on them because each of its elements is a run of mutations of the
whole seed, or a monomial map on the sphere with three punctures for `m = 2`.
-/

open scoped MatrixGroups

namespace FockGoncharov

universe u

open GarsideBaxter GarsideBaxter.DonaldsonThomas

/-- **The theorem of Goncharov and Shen on theta bases, proved.**

Route: that of Goncharov and Shen: a Donaldson–Thomas transformation gives the bases, and the
group acts by runs of mutations.
* The transformation is the composite of rotation, longest Weyl elements and duality, as in the
  proof of `hasClusterDTTransformation_mTriangulation`
  (`GarsideBaxter.DonaldsonThomas.exists_geometricRun`,
  `GarsideBaxter.DonaldsonThomas.exists_isClusterDTSequence_of_isSystemRun`).
* The cited theorem of Gross, Hacking, Keel and Kontsevich is replaced, as a departure, by a proof
  from the transformation of the inner block alone, without enough global monomials: all theta
  functions are finite (`GarsideBaxter.DonaldsonThomas.hasFiniteThetas_of_dt`), one element in
  every seed (`GarsideBaxter.DonaldsonThomas.thetaElement_run`), and a basis, also with frozen
  vertices (`GarsideBaxter.DonaldsonThomas.exists_thetaBases`).  What this takes from them is
  proved here: the cluster diagram with principal coefficients
  (`Cluster.IsScaledFullRank.exists_isClusterDiagram`), its natural coefficients
  (`Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_lineSum`) and the closure of the labels
  of finite theta functions under sums
  (`Cluster.ScatteringDiagram.finite_support_of_productCoeff_ne_zero`).
* That the seeds of all triangulations oriented alike form one mutation class is the connectivity
  of triangulations by exchanges without self-folded faces, each exchange a run of mutations
  (`GarsideBaxter.DonaldsonThomas.isTrackedRun_of_orientedAlike`).
* That mapping classes, the Weyl groups and the involution act by cluster transformations of the
  whole seed, which move each frozen vertex as they move its position on its boundary interval,
  is `GarsideBaxter.DonaldsonThomas.isTrackedRun_pushforward_of_preservesOn`,
  `GarsideBaxter.DonaldsonThomas.isTrackedRun_weylImage` and
  `GarsideBaxter.DonaldsonThomas.isTrackedRun_dual`; a run moves the labels by the inverse of its
  tropical run (`GarsideBaxter.DonaldsonThomas.IsTrackedRun.exists_groupClause`).
* On the sphere with three punctures for `m = 2` every vertex is inner, the matrix is zero and
  every element is a monomial map
  (`GarsideBaxter.DonaldsonThomas.Thrice.exists_monomial_groupImage`,
  `GarsideBaxter.DonaldsonThomas.exists_labelPerm_of_monomial`). -/
theorem thetaBasis_regularFunctions_proved {M : Type u} [TopologicalSpace M] {g b : ℕ}
    {P : Finset M}
    (o : TopManifold.Orientation 2 M) {m : ℕ}
    (hM : GarsideBaxter.IsAdmissibleDecoratedSurface M g b P) (hm : 2 ≤ m) :
    let S := ↥((P : Set M)ᶜ)
    (∃ (F E : Type) (T : Surface.IdealTriangulation S F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation S F E),
      (∀ f, Function.Injective (T.side f)) →
      let J := GarsideBaxter.SeedVertex T.side m
      let I := Cluster.InnerVertex T.side m
      let εJ : Matrix J J ℤ := GarsideBaxter.seedExchange T m
      let ex : Finset J := GarsideBaxter.innerSeedVertices T.side m
      let OnInner : (J → ℤ) → Prop := fun l => ∀ j, j ∉ ex → l j = 0
      let inner : I → J := GarsideBaxter.SeedVertex.ofInner
      let OnEdge : ∀ {F E : Type} (T : Surface.IdealTriangulation S F E),
          GarsideBaxter.SeedVertex T.side m → Set M → ℕ → Prop := fun {F E} T j e a =>
        ∃ (f : F) (k : Fin 3) (p : Cluster.TriangleVertex m),
          T.IsBoundaryEdge (T.side f k) ∧ GarsideBaxter.SeedVertex.ofFace f p = j ∧
          ![p.x, p.z, p.y] (k + 2) = 0 ∧ ![p.x, p.z, p.y] (k + 1) = a ∧
          Subtype.val '' T.edgeSet (T.side f k) = e
      let vs : List ex → List J := List.map Subtype.val
      let Keeps : Equiv.Perm J → Prop := fun π => ∀ j, π j ∈ ex ↔ j ∈ ex
      let var : ∀ V : Type, V → FractionRing (MvPolynomial V ℚ) := fun V i =>
        algebraMap (MvPolynomial V ℚ) _ (MvPolynomial.X i)
      let seed : List ex → Equiv.Perm J → Matrix J J ℤ := fun ks π =>
        ((vs ks).foldl (Cluster.matrixMutation id) εJ).submatrix π π
      let runX : List ex → Equiv.Perm J → J → FractionRing (MvPolynomial J ℚ) := fun ks π =>
        Cluster.xMutationRun εJ (vs ks) (var J) ∘ π
      let runA : List ex → Equiv.Perm J → J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) ℚ) :=
        fun ks π => Cluster.principalARun εJ (vs ks) (var (J ⊕ J)) ∘ Sum.map π π
      let eval : ∀ {V : Type} [Fintype V] {K : Type} [Field K],
          (V → K) → ((V → ℤ) →₀ ℚ) → K := fun x θ =>
        θ.sum fun a c => c * ∏ j, x j ^ a j
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      (∀ (F' E' : Type) [Fintype F'] (T' : Surface.IdealTriangulation S F' E')
          (D : Type u) [TopologicalSpace D] (Δ : Surface.IdealTriangulation D Unit (Fin 3))
          (o₀ : TopManifold.Orientation 2 D) (χ : F ⊕ F' → D → S),
        (∀ f, Function.Injective (T'.side f)) ∧
          T.IsFaceMapFamily Δ (χ ∘ Sum.inl) ∧ T'.IsFaceMapFamily Δ (χ ∘ Sum.inr) ∧
          (∀ f, o₀.PreservesOn o (Subtype.val ∘ χ f) Set.univ) →
          let J' := GarsideBaxter.SeedVertex T'.side m
          ∃ (ks : List ex) (π : J' ≃ J),
            let ex' := GarsideBaxter.innerSeedVertices T'.side m
            (∀ j : J', π j ∈ ex ↔ j ∈ ex') ∧
            (∀ (j : J') e a, OnEdge T' j e a → OnEdge T (π j) e a) ∧
            (∀ i j : J', i ∈ ex' ∨ j ∈ ex' →
              (vs ks).foldl (Cluster.matrixMutation id) εJ (π i) (π j) =
                GarsideBaxter.seedExchange T' m i j) ∧
            ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
              MvPolynomial.aeval x q ≠ 0 → ∀ L : FramedLocalSystem K m P,
                HasInnerCoordinates T L x → HasInnerCoordinates T' L
                  (Cluster.xMutationRun εJ (vs ks) (Function.extend inner x 1) ∘ π ∘
                    GarsideBaxter.SeedVertex.ofInner)) ∧
      ∃ (basisX : Module.Basis (J → ℤ) ℚ ↥(GarsideBaxter.frozenXUpperAlgebra εJ ex ℚ))
        (basisA : Module.Basis (J ⊕ J → ℤ) ℚ ↥(GarsideBaxter.frozenAPrinUpperAlgebra εJ ex ℚ))
        (basisI : Module.Basis (I → ℤ) ℚ
          ↥(Cluster.xUpperAlgebra (Cluster.mTriangulationExchange T m) ℚ)),
        (∀ p θ, GarsideBaxter.IsThetaFunction εJ ex p θ →
          (basisA p : FractionRing (MvPolynomial (J ⊕ J) ℚ)) = eval (var (J ⊕ J)) θ) ∧
        (∀ ks π, Keeps π →
          (∀ l, ∃ θ, GarsideBaxter.IsXThetaFunction (seed ks π) ex l θ) ∧
          (∀ l l₀ θ, GarsideBaxter.IsXThetaFunction (seed ks π) ex l θ →
            (∀ j, Cluster.tropicalARun εJ (vs ks) l₀ (π j) = l j) →
            (basisX l₀ : FractionRing (MvPolynomial J ℚ)) = eval (runX ks π) θ) ∧
          (∀ p, ∃ θ, GarsideBaxter.IsThetaFunction (seed ks π) ex p θ) ∧
          ∃ σ : Equiv.Perm (J ⊕ J → ℤ),
            ∀ p θ, GarsideBaxter.IsThetaFunction (seed ks π) ex p θ →
              (basisA (σ p) : FractionRing (MvPolynomial (J ⊕ J) ℚ)) = eval (runA ks π) θ) ∧
        (∀ l θ, GarsideBaxter.IsXThetaFunction εJ ex l θ →
          ((∀ a ∈ θ.support, OnInner a) ↔ OnInner l) ∧ (OnInner l →
            (basisI (l ∘ inner) : FractionRing (MvPolynomial I ℚ)) =
              eval (var I) (θ.mapDomain (· ∘ inner)))) ∧
        ∀ (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P), o.PreservesOn o h Set.univ →
          ∀ (w : P → Equiv.Perm (Fin m)) (dual : Bool),
          ∃ (f : ∀ (K : Type) [Field K], (J → K) → J → K) (τ : Equiv.Perm (J → ℤ)),
            (∀ (K : Type) [Field K] (x y : J → K),
              Set.EqOn x y ex → Set.EqOn (f K x) (f K y) ex) ∧
            GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
              (fun _ _ => FramedLocalSystem.IsIsomorphic) (fun _ _ => HasInnerCoordinates T)
              (fun _ _ => GarsideBaxter.IsGroupImage h hh w dual)
              (fun K _ (x : I → K) => f K (Function.extend inner x 1) ∘ inner) ∧
            (∀ l, OnInner (τ l) ↔ OnInner l) ∧
            (∃ q : MvPolynomial J ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : J → K),
              MvPolynomial.aeval x q ≠ 0 → ∀ l θ θ',
                GarsideBaxter.IsXThetaFunction εJ ex l θ →
                GarsideBaxter.IsXThetaFunction εJ ex (τ l) θ' →
                  eval (f K x) θ = eval x θ') ∧
            ((g = 0 ∧ b = 0 ∧ P.card = 3 ∧ m = 2 →
                w = 1 ∨ w = fun _ => Fin.revPerm) →
              ∃ ks π, Keeps π ∧
                (∀ (j : J) e a, OnEdge T j e a →
                  OnEdge T (π j) (h ⁻¹' e) (bif dual then m - a else a)) ∧
                (∀ i j, i ∈ ex ∨ j ∈ ex → seed ks π i j = εJ i j) ∧
                (∀ l j, Cluster.tropicalARun εJ (vs ks) (τ l) (π j) = l j) ∧
                (∀ (K : Type) [Field K] x, f K x = Cluster.xMutationRun εJ (vs ks) x ∘ π) ∧
                (∀ l θ, GarsideBaxter.IsXThetaFunction εJ ex l θ →
                  (basisX (τ l) : FractionRing (MvPolynomial J ℚ)) = eval (runX ks π) θ) ∧
                ∃ σ : Equiv.Perm (J ⊕ J → ℤ), ∀ p θ, GarsideBaxter.IsThetaFunction εJ ex p θ →
                  (basisA (σ p) : FractionRing (MvPolynomial (J ⊕ J) ℚ)) =
                    eval (runA ks π) θ) := by
  obtain ⟨⟨hMt, hP, hboundary⟩, hadm, hpunctures⟩ := hM
  intro S
  refine ⟨exists_idealTriangulation_injective_side hMt P hP hboundary hadm hpunctures, ?_⟩
  intro F E _ T hT J I εJ ex OnInner inner OnEdge vs Keeps var seed runX runA eval
  classical
  have : CompactSpace M := hMt.compactSpace
  have : T2Space M := hMt.t2Space
  have hm0 : 0 < m := by omega
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOfType hMt
  have hdt : Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) :=
    (exists_isClusterDTSequence_of_isSystemRun hm0 hT
      (exists_geometricRun hMt hboundary hpunctures hm T hT)).1
  set ι := innerSeedEmbedding T.side m
  have hsub : εJ.submatrix ι ι = Cluster.mTriangulationExchange T m := seedExchange_submatrix T
  have hexι : ∀ j, j ∈ ex ↔ ∃ i, ι i = j := fun _ => mem_innerSeedVertices
  have hskew : ∀ i ∈ ex, ∀ j, εJ i j = -εJ j i := fun i _ j => seedExchange_skew i j
  have hdtI : Cluster.HasClusterDTTransformation (εJ.submatrix ι ι) := hsub.symm ▸ hdt
  have hfin : HasFiniteThetas εJ ex :=
    hasFiniteThetas_of_dt hskew (hasClusterDTTransformation_block ι.injective hexι hdtI)
  have hbases := exists_thetaBases ι.injective hexι hskew hdtI
  rw [hsub] at hbases
  obtain ⟨hseeds, basisX, basisI, basisA, hX, hI, hA, hσ⟩ := hbases
  refine ⟨hdt, fun F' E' _ T' D _ Δ o₀ χ hT' => ?_, basisX, basisA, basisI, hA,
    fun ks π hπ => ⟨(hseeds ks π hπ).2, fun l l₀ θ hθ => hX ks π l l₀ θ hπ hθ,
      (hseeds ks π hπ).1, hσ ks π hπ⟩,
    fun l θ hθ => ⟨⟨fun h => h l (mem_support_of_isXThetaFunction hskew hfin hθ),
      fun hl => (hI l θ hl hθ).1⟩, fun hl => (hI l θ hl hθ).2.trans
        (sum_restrict (J := J) inner _ θ).symm⟩,
    fun h hh ho w dual => ?_⟩
  · obtain ⟨hT', hχ, hχ', ho'⟩ := hT'
    obtain ⟨ks, π, hex, hpos, hret, q, hq, hqL⟩ := (isTrackedRun_of_orientedAlike hMt hm hT hT' hχ
      hχ' (fun f => ho' (Sum.inl f)) fun f => ho' (Sum.inr f)).exists_seedClause
    refine ⟨ks, π, hex, fun j e a hj => hpos j (e, a) hj, hret, q * ∏ i, MvPolynomial.X i,
      mul_ne_zero hq (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i),
      fun K _ _ x hqx => ?_⟩
    rw [map_mul] at hqx
    obtain ⟨hqx, hx⟩ := mul_ne_zero_iff.1 hqx
    simp only [map_prod, MvPolynomial.aeval_X] at hx
    exact hqL K x (fun i => Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i)) hqx
  set Φ : SystemRel m P := fun _ _ L L' => GarsideBaxter.IsGroupImage h hh w dual L L'
  by_cases hgen : g = 0 ∧ b = 0 ∧ P.card = 3 ∧ m = 2 →
      w = 1 ∨ w = fun _ => Fin.revPerm
  · have hrun : IsTrackedRun T T (fun key => (h ⁻¹' key.1, if dual then m - key.2 else key.2)) Φ :=
      isTrackedRun_groupImage (isTrackedRun_pushforward_of_preservesOn hMt hm T hT h hh ho)
        (isTrackedRun_weylImage hMt hboundary hpunctures hm hT w fun hc =>
          (hgen hc).imp congrFun congrFun)
        (isTrackedRun_dual (T := T) hm hT)
    obtain ⟨ks, π, πI, ks', τ, hval, hπ, hex, hpos, hret, hτ, hinner, hmap⟩ :=
      hrun.exists_groupClause hm0
    obtain ⟨q, hq, hqval⟩ := exists_sum_eq_of_generic
      (fun j K _ _ x => Cluster.xMutationRun εJ (ks'.map Subtype.val) x (π j))
      fun j => isPositiveRational_run (ks'.map Subtype.val) εJ
        (fun a _ _ _ x => x a) IsPositiveRational.coord (π j)
    obtain ⟨σ, hσ'⟩ := hσ ks' π hex
    have hbasis : ∀ l θ, GarsideBaxter.IsXThetaFunction εJ ex l θ →
        (basisX (τ l) : FractionRing (MvPolynomial J ℚ)) = eval (runX ks' π) θ :=
      fun l θ hθ => hX ks' π l (τ l) θ hex ((isXThetaFunction_congr hret).2 hθ) (hτ l)
    refine ⟨fun K _ x j => Cluster.xMutationRun εJ (ks'.map Subtype.val) x (π j), τ,
      fun K _ x y hxy j hj => ?_, hmap, hinner, ⟨q, hq, fun K _ _ x hqx l θ θ' hθ hθ' => ?_⟩,
      fun _ => ⟨ks', π, hex, fun j e a hj => by
        cases dual <;> exact hpos j (e, a) hj, hret, hτ, fun _ _ _ => rfl, hbasis,
        σ, fun p θ hθ => hσ' p θ ((isThetaFunction_congr hret).2 hθ)⟩⟩
    · -- a run at inner vertices reads the inner coordinates alone at an inner vertex
      obtain ⟨i, rfl⟩ := (hexι j).1 hj
      show Cluster.xMutationRun εJ _ x (π (ι i)) = Cluster.xMutationRun εJ _ y (π (ι i))
      rw [hval, show π (ι i) = ι (πI i) from hπ i]
      refine (xMutationRun_injective ι.injective ks
        (fun a c => congrFun (congrFun hsub a) c) x (πI i)).trans
          (Eq.trans ?_ (xMutationRun_injective ι.injective ks
            (fun a c => congrFun (congrFun hsub a) c) y (πI i)).symm)
      exact congrArg (fun z => Cluster.xMutationRun _ ks z (πI i))
        (funext fun c => hxy ((hexι _).2 ⟨c, rfl⟩))
    · -- both sides are values of the member of the basis with the label `τ l`
      refine hqval K x hqx θ θ' ((hbasis l θ hθ).symm.trans ?_)
      exact hX [] 1 (τ l) (τ l) θ' (fun _ => Iff.rfl)
        ((isXThetaFunction_congr fun _ _ _ => rfl).2 hθ') fun _ => rfl
  · obtain ⟨⟨rfl, rfl, hcard, rfl⟩, -⟩ := Classical.not_imp.1 hgen
    have hsurj := surjective_innerVertex_val_of_boundary_eq_empty (T := T) (m := 2)
      (hMt.topManifold_boundary_eq_empty_iff.2 rfl)
    have hall : ∀ j : J, j ∈ ex := fun j => mem_innerSeedVertices.2 (hsurj j)
    let e : I ≃ J := Equiv.ofBijective _ ⟨Subtype.val_injective, hsurj⟩
    have h0 : εJ = 0 := by
      ext a c
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨c, rfl⟩ := e.surjective c
      exact (congrFun (congrFun hsub a) c).trans
        (by rw [Thrice.mTriangulationExchange_eq_zero hMt hcard hT]; rfl)
    obtain ⟨A, B, hAB, hmono⟩ := Thrice.exists_monomial_groupImage hMt hcard hT
      (isTrackedRun_pushforward_of_preservesOn hMt hm T hT h hh ho).isSystemRun
      (isTrackedRun_dual (T := T) hm hT).isSystemRun w dual
    obtain ⟨f, τI, hf, hval⟩ := exists_labelPerm_of_monomial hAB hm0 hmono
    refine ⟨fun K _ x j => f K (x ∘ e) (e.symm j), (e.arrowCongr (Equiv.refl ℤ)).permCongr τI,
      fun K _ x y hxy j _ => ?_, ?_,
      fun l => iff_of_true (fun j hj => absurd (hall j) hj) (fun j hj => absurd (hall j) hj),
      ⟨∏ j, MvPolynomial.X j, Finset.prod_ne_zero_iff.2 fun j _ => MvPolynomial.X_ne_zero j,
        fun K _ _ x hqx l θ θ' hθ hθ' => ?_⟩, fun hc => absurd hc hgen⟩
    · exact congrArg (fun z => f K z (e.symm j)) (funext fun i => hxy (hall (e i)))
    · have heq : (fun (K : Type) (_ : Field K) (x : I → K) (i : I) =>
          f K (Function.extend inner x 1 ∘ e) (e.symm (inner i))) = f := by
        funext K _ x i
        refine congr (congrArg (f K) (funext fun c => ?_)) (e.symm_apply_apply i)
        exact Subtype.val_injective.extend_apply x 1 c
      exact Eq.mpr (congrArg (fun g => GarsideBaxter.IsBirationallyEqual
        (Obj := fun K _ => FramedLocalSystem K 2 P) (fun _ _ L L' => L.IsIsomorphic L')
        (fun _ _ L x => HasInnerCoordinates T L x) (fun K _ => Φ K) g) heq) hf
    simp only [map_prod, MvPolynomial.aeval_X] at hqx
    have hx : ∀ j, x j ≠ 0 := fun j => Finset.prod_ne_zero_iff.1 hqx j (Finset.mem_univ j)
    obtain rfl : θ = Finsupp.single l 1 :=
      eq_single_of_isXThetaFunction_zero (h0 ▸ hfin) (by rw [← h0]; exact hθ)
    obtain rfl : θ' = Finsupp.single _ 1 :=
      eq_single_of_isXThetaFunction_zero (h0 ▸ hfin) (by rw [← h0]; exact hθ')
    show (Finsupp.single l (1 : ℚ)).sum (fun a c => (c : K) * ∏ j, f K (x ∘ e) (e.symm j) ^ a j) =
      (Finsupp.single ((e.arrowCongr (Equiv.refl ℤ)).permCongr τI l) (1 : ℚ)).sum
        fun a c => (c : K) * ∏ j, x j ^ a j
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      ← e.prod_comp, ← e.prod_comp]
    simp only [Equiv.symm_apply_apply]
    refine congrArg (fun r : K => ((1 : ℚ) : K) * r)
      ((hval K (x ∘ e) (fun i => hx (e i)) fun i => l (e i)).trans
        (Finset.prod_congr rfl fun i _ => congrArg (x (e i) ^ ·) ?_))
    show τI (fun i => l (e i)) i = τI (fun i => l (e i)) (e.symm (e i))
    rw [Equiv.symm_apply_apply]

end FockGoncharov
