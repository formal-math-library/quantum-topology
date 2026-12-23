/-
The symmetric monoidal infinity-category of pointed objects as cones under the unit.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Fibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Initial
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.HigherCat.PointedMorita
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration

/-!
# The cones under an empty tensor product

Let `q` be a symmetric monoidal infinity-category and `z` a vertex over the pointed set with no
other point, an empty tensor product.  Followed by `q`, the projection of the cones under `z` is
the symmetric monoidal infinity-category of pointed objects of `q`.

## Main results

* `InfinityCat.isPointedObjects_conesTail`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {X : SSet.{u}}

section Nerve

variable {D : Type u} [Category.{0} D] {q : X ⟶ nerve D} {z : X _⦋0⦌}

/-- The source of an edge of cones is a face of the triangle it is. -/
theorem conesFrom_δ_one {z : X _⦋0⦌} (E : (conesFrom z : SSet.{u}) _⦋1⦌) :
    ((conesFrom z : SSet.{u}).δ 1 E).1 = X.δ 2 (E.1 : X _⦋2⦌) :=
  decalage_δ 1 E.1

/-- The target of an edge of cones is a face of the triangle it is. -/
theorem conesFrom_δ_zero {z : X _⦋0⦌} (E : (conesFrom z : SSet.{u}) _⦋1⦌) :
    ((conesFrom z : SSet.{u}).δ 0 E).1 = X.δ 1 (E.1 : X _⦋2⦌) :=
  decalage_δ 0 E.1

/-- The target of a coCartesian edge out of a coCartesian cone is coCartesian. -/
theorem isCoCartesianEdge_target_conesTail (hq : InnerFibration q)
    (E : (conesFrom z : SSet.{u}) _⦋1⦌)
    (h₁ : IsCoCartesianEdge q ((conesFrom z : SSet.{u}).δ 1 E).1)
    (h₀ : IsCoCartesianEdge q ((conesTail z).app _ E)) :
    IsCoCartesianEdge q ((conesFrom z : SSet.{u}).δ 0 E).1 := by
  rw [conesFrom_δ_one] at h₁
  exact (conesFrom_δ_zero E).symm ▸ IsCoCartesianEdge.comp_triangle hq E.1 h₁ h₀

/-- A map keeps a coCartesian edge if it keeps some coCartesian edge over the same arrow with the
same source. -/
theorem isCoCartesianEdge_app_of_exists {A B : SSet.{u}} {D' : Type u} [Category.{0} D']
    {p : A ⟶ nerve D} {q : B ⟶ nerve D'} (T : A ⟶ B) (hp : InnerFibration p)
    (hq : InnerFibration q) {e e' : A _⦋1⦌} (he : IsCoCartesianEdge p e)
    (hs : A.δ 1 e' = A.δ 1 e) (hpe : p.app _ e' = p.app _ e) (he' : IsCoCartesianEdge p e')
    (hTe : IsCoCartesianEdge q (T.app _ e')) : IsCoCartesianEdge q (T.app _ e) := by
  obtain ⟨t, ht₂, ht₁, ht⟩ := he'.exists_two_simplex e hs.symm ((nerve D).σ 1 (p.app _ e))
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans hpe.symm)
    (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
  let w := A.δ 0 t
  have hw : IsCoCartesianEdge p w := .of_triangle hp t (ht₂ ▸ he') (ht₁ ▸ he)
  have hwp : p.app _ w = (nerve D).σ 0 ((nerve D).δ 0 (p.app _ e)) := by
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := hw.isEquivalenceEdge_of_degenerate hp hwp
  have hwq : IsCoCartesianEdge q (T.app _ w) :=
    isCoCartesianEdge_of_isEquivalenceEdge hq
      (SSet.isEquivalenceEdge_of_edge_eq (e := (Edge.mk' w).map T) rfl ⟨I.map T⟩)
  have h := IsCoCartesianEdge.comp_triangle hq (T.app _ t)
    (by rw [← δ_naturality_apply, ht₂]; exact hTe)
    (by rw [← δ_naturality_apply]; exact hwq)
  rwa [← δ_naturality_apply, ht₁] at h

/-- The projection of the cones under a vertex keeps coCartesian edges. -/
theorem isCoCartesianEdge_app_conesTail (hq : IsCoCartesianFibration q) [Quasicategory X]
    (e : (conesFrom z : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (conesTail z ≫ q) e) :
    IsCoCartesianEdge q ((conesTail z).app _ e) := by
  let p := conesTail z ≫ q
  obtain ⟨g, hg₁, hg, hgc⟩ := hq.2 ((conesTail z).app _ ((conesFrom z : SSet.{u}).δ 1 e))
    (p.app _ e) (δ_naturality_apply p 1 e).symm
  obtain ⟨e', he'₁, he', he'c⟩ := (isCoCartesianFibration_conesTail z).2 _ g hg₁
  exact isCoCartesianEdge_app_of_exists (conesTail z)
    ((isCoCartesianFibration_conesTail z).comp hq).1 hq.1 he he'₁
    ((congrArg (fun y => q.app _ y) he').trans hg) (he'c.comp (he' ▸ hgc)) (he'.symm ▸ hgc)

end Nerve

/-- The pointed set with no other point has one arrow to each pointed set. -/
theorem subsingleton_pt_zero_hom (d : FinPtd.{u}) :
    Subsingleton ((NFin.pt.{u} 0 : ComposableArrows FinPtd.{u} 0).obj 0 ⟶ d) :=
  inferInstanceAs (Subsingleton (Fin 0 → Option (Fin d.card)))

variable {q : X ⟶ NFin.{u}} {z : X _⦋0⦌}

/-- An empty tensor product has a coCartesian edge to every pointed set. -/
theorem exists_coCartesian_conesFrom (hq : IsCoCartesianFibration q)
    (hz : q.app _ z = NFin.pt 0) (n : ℕ) :
    ∃ a : (fibre (conesTail z ≫ q) (NFin.pt n) : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q a.1.1 ∧
        q.app _ a.1.1 = (nerve.edgeMk (C := FinPtd.{u})
          (fun i : Fin 0 => (i.elim0 : Option (Fin n)))).edge := by
  let f : Edge (NFin.pt.{u} 0) (NFin.pt n) :=
    nerve.edgeMk (C := FinPtd.{u}) (fun i : Fin 0 => (i.elim0 : Option (Fin n)))
  obtain ⟨e, he₁, he, hec⟩ := hq.2 z f.edge (f.src_eq.trans hz.symm)
  let e' : (decalage X) _⦋0⦌ := e
  have ha : e' ∈ (conesFrom z).obj _ := by
    refine Eq.trans ?_ he₁
    exact congrArg (fun g => X.map (Quiver.Hom.op g) e)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
  refine ⟨⟨⟨e', ha⟩, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, hec, he⟩
  change q.app _ (X.δ 0 e) = _
  rw [δ_naturality_apply, he, f.tgt_eq]

/-- The cones under an empty tensor product of a symmetric monoidal infinity-category form one,
that of pointed objects. -/
theorem isPointedObjects_conesTail [hq : IsSymmetricMonoidal q] (hz : q.app _ z = NFin.pt 0) :
    IsPointedObjects q (conesTail z ≫ q) (conesTail z) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : InnerFibration q := hq.1.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let p := conesTail z ≫ q
  have hU := isCoCartesianFibration_conesTail z
  have hUall := isCoCartesianEdge_conesTail z
  have hp : IsCoCartesianFibration p := hU.comp hq.1
  have : InnerFibration p := hp.1
  have hzs : ∀ d, Subsingleton ((q.app _ z : ComposableArrows FinPtd.{u} 0).obj 0 ⟶ d) :=
    hz ▸ subsingleton_pt_zero_hom
  -- the restriction of the projection to a fibre
  have hsq : ∀ n, IsPullback (fibre p (NFin.pt n)).ι (fibreComp (conesTail z) q (NFin.pt n))
      (conesTail z) (fibre q (NFin.pt n)).ι := fun n =>
    isPullback_fromPreimage (conesTail z) (fibre q (NFin.pt n))
  have hfib : ∀ n, IsCoCartesianFibration (fibreComp (conesTail z) q (NFin.pt n)) ∧
      ∀ e, IsCoCartesianEdge (fibreComp (conesTail z) q (NFin.pt n)) e := fun n =>
    ⟨hU.of_isPullback (hsq n), fun e => .of_isPullback (hsq n) (hUall _)⟩
  refine ⟨⟨hp, fun n => ?_⟩, ⟨rfl, isCoCartesianEdge_app_conesTail hq.1⟩, hU, hUall, ?_⟩
  · obtain ⟨F, hF, hFe⟩ := hq.2 n
    have key : ∀ i, ∃ F' : (fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1),
        IsAssociatedFunctor p (NFin.rho n i) F' ∧
          F' ≫ fibreComp (conesTail z) q (NFin.pt 1) =
            fibreComp (conesTail z) q (NFin.pt n) ≫ F i ∧
          ∀ a : (fibre p (NFin.pt n) : SSet.{u}) _⦋0⦌, IsCoCartesianEdge q a.1.1 →
            IsCoCartesianEdge q (F'.app _ a).1.1 := fun i => by
      obtain ⟨h, ⟨hh, hhc⟩, hh₀, hh₁⟩ := hF i
      obtain ⟨G, hG, hG₀, -⟩ := hU.exists_coCartesian_homotopy (fibre p (NFin.pt n)).ι
        (fibreComp (conesTail z) q (NFin.pt n) ▷ Δ[1] ≫ h)
        (by rw [ι₀_comp_assoc, hh₀]; exact Subcomplex.fromPreimage_ι _ _)
      have hGp : G ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho n i).edge := by
        rw [← Category.assoc, hG, Category.assoc, hh, whiskerRight_snd_assoc]
      have hend : (ι₁ ≫ G) ≫ p = const (NFin.pt 1) := by
        rw [Category.assoc, hGp, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one,
          (NFin.rho n i).tgt_eq]
      let F' : (fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1) :=
        Subcomplex.lift (ι₁ ≫ G) (range_le_fibre _ _ _ hend)
      have hGe : ∀ k, IsCoCartesianEdge q ((conesTail z).app _
          (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G))) := fun k => by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hG, ← Category.assoc, lift_whiskerRight,
          const_comp]
        exact hhc _
      refine ⟨F', ⟨G, ⟨hGp, fun k => (hUall _).comp (hGe k)⟩, hG₀,
        (Subcomplex.lift_ι _ _).symm⟩, ?_, fun a ha => ?_⟩
      · rw [← cancel_mono (fibre q (NFin.pt 1)).ι, Category.assoc, Category.assoc, ← hh₁]
        refine (congrArg (F' ≫ ·)
          (Subcomplex.fromPreimage_ι (fibre q (NFin.pt 1)) (conesTail z))).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ conesTail z) (Subcomplex.lift_ι _ _)).trans ?_
        rw [Category.assoc, hG, ι₁_comp_assoc]
      · let E := SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ G)
        have hE : ∀ j : Fin 2, (SSet.yonedaEquiv.symm E).app _ (stdSimplex.obj₀Equiv.symm j) =
            G.app _ (a, stdSimplex.obj₀Equiv.symm j) := fun j => by
          rw [Equiv.symm_apply_apply]
          exact congrArg (fun y => G.app _ (y, stdSimplex.obj₀Equiv.symm j))
            (const_app_zero a (stdSimplex.obj₀Equiv.symm j))
        have h₁ : (conesFrom z : SSet.{u}).δ 1 E = a.1 :=
          (yonedaEquiv_symm_app_zero E).symm.trans
            ((hE 0).trans (congrArg (fun ψ : (fibre p (NFin.pt n) : SSet.{u}) ⟶ _ =>
              ψ.app _ a) hG₀))
        have h₀ : (conesFrom z : SSet.{u}).δ 0 E = (F'.app _ a).1 :=
          (yonedaEquiv_symm_app_one E).symm.trans (hE 1)
        exact h₀ ▸ isCoCartesianEdge_target_conesTail hq.1.1 E (h₁.symm ▸ ha) (hGe a)
    choose F' hF' hFF' hF'c using key
    obtain ⟨a, hac, -⟩ := exists_coCartesian_conesFrom hq.1 hz n
    refine ⟨F', hF', ?_⟩
    refine isEquivalence_of_isStronglyInitial (hfib n).1 (hfib n).2
      (IsCoCartesianFibration.piMap fun _ : Fin n => (hfib 1).1)
      (fun e => IsCoCartesianEdge.piMap fun _ => (hfib 1).2 _) hFe (Pi.lift F')
      (Pi.hom_ext _ _ fun i => ?_) (isStronglyInitial_fibre_conesTail hzs a hac)
      (IsStronglyInitial.piMk fun i => ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (Pi.lift F' ≫ ·) (Limits.Pi.map_π _ i)).trans
        ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Pi.lift_π F' i)).trans ?_)
      exact (hFF' i).trans ((congrArg (_ ≫ ·) (Pi.lift_π F i)).symm.trans
        (Category.assoc _ _ _).symm)
    · exact (congrArg (fun ψ : (fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1) =>
        ψ.app _ a) (Pi.lift_π F' i)).symm ▸ isStronglyInitial_fibre_conesTail hzs _ (hF'c i a hac)
  · obtain ⟨a, hac, ha⟩ := exists_coCartesian_conesFrom hq.1 hz 1
    have hc : (X.σ 0 (a.1.1 : X _⦋1⦌) : (decalage X) _⦋1⦌) ∈ (conesFrom z).obj _ := by
      refine Eq.trans ?_ a.1.2
      show X.map (apexHom 1).op (X.map (SimplexCategory.σ 0).op a.1.1) = _
      refine (Functor.map_comp_apply X _ _ _).symm.trans ?_
      rw [← op_comp]
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => X.map g.op a.1.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl)))
    let e : (conesFrom z : SSet.{u}) _⦋1⦌ := ⟨X.σ 0 (a.1.1 : X _⦋1⦌), hc⟩
    have het : (conesTail z).app _ e = a.1.1 := δ_comp_σ_self_apply (i := (0 : Fin 2)) _
    refine ⟨e, a, ?_, (hUall e).comp (het.symm ▸ hac), ?_,
      isStronglyInitial_fibre_conesTail hzs a hac⟩
    · refine ((congrArg (fun y => q.app _ y) het).trans ha).trans ?_
      exact congrArg (fun f => (nerve.edgeMk (C := FinPtd.{u}) f).edge)
        (funext fun i : Fin 0 => i.elim0)
    · exact Subtype.ext ((conesFrom_δ_zero e).trans (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _))

end InfinityCat
