/-
Families of objects over singular manifolds are an `∞`-operad.
-/
import Canon.Lemmas.Checks.FactorizationHomology.FamiliesProduct
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad
import Canon.Lemmas.StratifiedFactorization.MemberCoCartesian
import Canon.Lemmas.StratifiedFactorization.SurvivorLifts

/-!
# The operads over a manifold are `∞`-operads

Let `f : E ⟶ snglrNerve` be a right fibration.  The families of objects of `E` are an `∞`-operad:
inert maps keep some members, and objects over `⟨1⟩` are the members of one family, which is their
product.  The families with members in a set of objects are one too, being closed under both.
For the slice over a manifold these are the operads of manifolds and of disks over it.

## Main results

* `InfinityCat.IsInfinityOperad.fullSubcomplex`, `InfinityCat.IsInfinityOperad.of_iso`
* `BManifold.isInfinityOperad_familyProj`, `BManifold.isInfinityOperad_familiesOf`
* `BManifold.isInfinityOperad_mfldOver`, `BManifold.isInfinityOperad_diskOver`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Topology.SnglrFam SimplicialCategory

universe u

namespace InfinityCat

variable {O : SSet.{u}} {p : O ⟶ NFin.{u}}

/-- A full part of an `∞`-operad is an `∞`-operad, if inert maps have coCartesian lifts within it
and objects over `⟨1⟩` in it are the members of one in it. -/
theorem IsInfinityOperad.fullSubcomplex (hp : IsInfinityOperad p) {P : Set (O _⦋0⦌)}
    (h₁ : ∀ x ∈ P, ∀ g : NFin.{u} _⦋1⦌, NFin.IsInertEdge g → NFin.δ 1 g = p.app _ x →
      ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ O.δ 0 e ∈ P ∧ p.app _ e = g ∧ IsCoCartesianEdge p e)
    (h₂ : ∀ (n : ℕ) (c : Fin n → O _⦋0⦌), (∀ i, c i ∈ P) → (∀ i, p.app _ (c i) = NFin.pt 1) →
      ∃ x ∈ P, ∃ e : Fin n → O _⦋1⦌, p.app _ x = NFin.pt n ∧ ∀ i, O.δ 1 (e i) = x ∧
        O.δ 0 (e i) = c i ∧ p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i)) :
    IsInfinityOperad ((InfinityCat.fullSubcomplex O P).ι ≫ p) := by
  have := hp.1
  have hmem {e : O _⦋1⦌} (h₁ : O.δ 1 e ∈ P) (h₀ : O.δ 0 e ∈ P) :
      e ∈ (InfinityCat.fullSubcomplex O P).obj (op ⦋1⦌) :=
    mem_fullSubcomplex_of_edge (Edge.mk' e) h₁ h₀
  refine ⟨quasicategory_fullSubcomplex _, fun x g hg hx => ?_, fun n x e hx he => ?_,
    fun n c hc => ?_⟩
  · have hxP := (vertex_mem_fullSubcomplex_iff _).1 x.2
    obtain ⟨e, hs, ht, hg, h⟩ := h₁ x.1 hxP g hg hx
    exact ⟨⟨e, hmem (hs.symm ▸ hxP) ht⟩, Subtype.ext hs, hg,
      isCoCartesianEdge_fullSubcomplex_ι_comp p _ _ h⟩
  · refine Published2.isRelativeProduct_fullSubcomplex
      (hp.2.2.1 n x.1 (fun i => (e i).1) hx fun i => ?_)
    obtain ⟨hs, hr, h⟩ := he i
    obtain ⟨e₀, hs₀, ht₀, hr₀, h₀⟩ := h₁ x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) _
      (NFin.isInertEdge_rho n i) ((NFin.rho n i).src_eq.trans hx.symm)
    exact ⟨congrArg Subtype.val hs, hr, isCoCartesianEdge_app_ι_of_lift (D := FinPtd) h
      (hs₀.trans (congrArg Subtype.val hs).symm) (hr₀.trans hr.symm) h₀ ht₀⟩
  · have hcP := fun i => (vertex_mem_fullSubcomplex_iff _).1 (c i).2
    obtain ⟨x, hxP, e, hx, he⟩ := h₂ n (fun i => (c i).1) hcP hc
    exact ⟨⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩, fun i => ⟨e i, hmem ((he i).1.symm ▸ hxP)
      ((he i).2.1.symm ▸ hcP i)⟩, hx, fun i => ⟨Subtype.ext (he i).1, Subtype.ext (he i).2.1,
        (he i).2.2.1, isCoCartesianEdge_fullSubcomplex_ι_comp p _ _ (he i).2.2.2⟩⟩

/-- An `∞`-operad, read along an isomorphism. -/
theorem IsInfinityOperad.of_iso {O' : SSet.{u}} (i : O' ≅ O) (hp : IsInfinityOperad p) :
    IsInfinityOperad (i.hom ≫ p) := by
  have := hp.1
  have hi {d : SimplexCategoryᵒᵖ} (z : O.obj d) : i.hom.app d (i.inv.app d z) = z :=
    ConcreteCategory.congr_hom (congr_app i.inv_hom_id _) z
  have hi' {d : SimplexCategoryᵒᵖ} (z : O'.obj d) : i.inv.app d (i.hom.app d z) = z :=
    ConcreteCategory.congr_hom (congr_app i.hom_inv_id _) z
  have hc {e : O _⦋1⦌} (he : IsCoCartesianEdge p e) :
      IsCoCartesianEdge (i.hom ≫ p) (i.inv.app _ e) :=
    .of_isPullback (t := i.hom) (g := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) ((hi e).symm ▸ he)
  have hc' {e : O' _⦋1⦌} (he : IsCoCartesianEdge (i.hom ≫ p) e) :
      IsCoCartesianEdge p (i.hom.app _ e) :=
    .of_isPullback (t := i.inv) (g := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) ((hi' e).symm ▸ he)
  refine ⟨quasicategory_of_iso i.symm, fun x g hg hx => ?_, fun n x e hx he => ?_,
    fun n c hc₁ => ?_⟩
  · obtain ⟨e, h₁, h₂, h₃⟩ := hp.2.1 _ g hg hx
    exact ⟨i.inv.app _ e, (δ_naturality_apply i.inv 1 e).symm.trans ((congrArg _ h₁).trans (hi' x)),
      (congrArg (p.app _) (hi e)).trans h₂, hc h₃⟩
  · intro k ω₀ σ τ₀ τ h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨ω, hω, hω', hσ⟩ := hp.2.2.1 n _ (fun j => i.hom.app _ (e j)) hx (fun j =>
      ⟨(δ_naturality_apply i.hom 1 _).symm.trans (congrArg _ (he j).1), (he j).2.1, hc' (he j).2.2⟩)
      k (ω₀ ≫ i.hom) (fun j => σ j ≫ i.hom) τ₀ τ (fun v hv => congrArg (i.hom.app _) (h₁ v hv))
      (fun j => congrArg (i.hom.app _) (h₂ j))
      (fun j m s t h => congrArg (i.hom.app m) (h₃ j m s t h))
      (h₄.trans (Category.assoc _ _ _).symm) (fun j => (h₅ j).trans (Category.assoc _ _ _).symm) h₆
    refine ⟨ω ≫ i.inv, by simp [reassoc_of% hω], by simp [hω'], fun j => ?_⟩
    obtain ⟨σ', h, h', h''⟩ := hσ j
    exact ⟨σ' ≫ i.inv, by simp [reassoc_of% h], by simp [h'], by simp [reassoc_of% h'']⟩
  · obtain ⟨x, e, hx, he⟩ := hp.2.2.2 n (fun j => i.hom.app _ (c j)) hc₁
    refine ⟨i.inv.app _ x, fun j => i.inv.app _ (e j), (congrArg (p.app _) (hi x)).trans hx,
      fun j => ⟨(δ_naturality_apply i.inv 1 _).symm.trans (congrArg _ (he j).1),
        (δ_naturality_apply i.inv 0 _).symm.trans ((congrArg _ (he j).2.1).trans (hi' _)),
        (congrArg (p.app _) (hi _)).trans (he j).2.2.1, hc (he j).2.2.2⟩⟩

end InfinityCat

namespace BManifold

variable {E : SSet.{1}} {f : E ⟶ snglrNerve} [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- Objects over `⟨1⟩` are the members of one over `⟨n⟩`, with coCartesian edges to them. -/
theorem exists_family_of_members [InnerFibration f] {n : ℕ}
    (c : Fin n → (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋0⦌)
    (hc : ∀ i, (familyProj f).app _ (c i) = NFin.pt 1) :
    ∃ x : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋0⦌,
      (familyProj f).app _ x = NFin.pt n ∧
      (∀ m h, ∃ i m' h', x.lift (𝟙 _) m h = Members.lift (c i) (𝟙 _) m' h') ∧
      ∀ i, ∃ e : Edge x (c i), (familyProj f).app _ e.edge = (NFin.rho n i).edge ∧
        IsCoCartesianEdge (familyProj f) e.edge := by
  obtain ⟨x, hx, hxc⟩ := exists_memberAt_eq c fun i =>
    isOverPt_base f ((vertex_mem_fibre_iff _ _ _).2 (hc i))
  let x' : (fibre (familyProj f) (NFin.pt n) : SSet.{1}) _⦋0⦌ := ⟨x, mem_of_isOverPt hx⟩
  refine ⟨x, (vertex_mem_fibre_iff _ _ _).1 x'.2, fun m hm => ?_, fun i => ?_⟩
  · obtain ⟨i, rfl, -⟩ := existsUnique_markAt (isOverPt_map hx (𝟙 _)) m hm
    have h := (forget_markAt (isOverPt_memberSimplex (isOverPt_map hx (𝟙 _)) i) (0 : Fin 1)).trans
      (map_memberSimplex_eq hx (𝟙 _) _ i)
    exact ⟨i, _, h.trans (congrArg (fun z => snglrTensorNerve.map (𝟙 _) (Members.base z)) (hxc i)),
      (memberAt_lift x hx i (𝟙 _) _ h).symm.trans (lift_eq_of_eq (hxc i) rfl _ _)⟩
  · rw [← hxc i]
    refine ⟨MapEdge.component (familyTransformation f n i) (ι₀_comp_familyTransformation f n i)
      (ι₁_comp_familyTransformation f n i) x', (SSet.yonedaEquiv_comp _ _).symm.trans ?_,
      isCoCartesianEdge_familyTransformation f n i x'⟩
    rw [Category.assoc, familyTransformation_comp_proj]
    exact component_snd_yonedaEquiv_symm _ x'

/-- **Families of objects over singular manifolds are an `∞`-operad.** -/
theorem isInfinityOperad_familyProj (hf : IsRightFibration f) :
    IsInfinityOperad (familyProj f) := by
  have := hf.innerFibration
  have : Quasicategory snglrTensorNerve :=
    inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  have hp : InnerFibration snglrTensorNerve.proj :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have hq := innerFibration_toBase f
  have hi : InnerFibration (familyProj f) := ⟨innerFibrations.comp_mem _ _ hq.mem hp.mem⟩
  have := isSymmetricMonoidal_proj hasCopairs
  refine ⟨quasicategory_of_innerFibration (familyProj f), fun x g hg h => ?_, fun n x e hx he => ?_,
    fun n c hc => ?_⟩
  · obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_inert_lift f x g hg h
    exact ⟨e, h₁, h₂, h₃⟩
  · refine isRelativeProduct_familyProj hf hx (fun i => (he i).2.1)
      (Checks.SymmetricMonoidalOperad.isRelativeProduct n _ _ hx fun i =>
        ⟨congrArg Members.base (he i).1, (he i).2.1, ?_⟩)
    obtain ⟨w, h₁, h₂, h₃, h₄, -⟩ := exists_inert_lift f x (NFin.rho n i).edge
      (NFin.isInertEdge_rho n i) ((NFin.rho n i).src_eq.trans hx.symm)
    exact IsCoCartesianEdge.app_of_same_source hi hp (alongMembers.toBase _ _ f) (he i).2.2 h₃
      ((he i).1.trans h₁.symm) (h₂.trans (he i).2.1.symm) h₄
  · obtain ⟨x, hx, -, he⟩ := exists_family_of_members c hc
    choose e he using he
    exact ⟨x, fun i => (e i).edge, hx, fun i => ⟨(e i).src_eq, (e i).tgt_eq, he i⟩⟩

variable (f) in
/-- The families of objects whose members are in `A`. -/
abbrev familiesOf (A : Set (E _⦋0⦌)) :
    (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | ∀ m h, Members.lift x (𝟙 _) m h ∈ A}

/-- The families of objects in a set are an `∞`-operad. -/
theorem isInfinityOperad_familiesOf (hf : IsRightFibration f) (A : Set (E _⦋0⦌)) :
    IsInfinityOperad ((familiesOf f A).ι ≫ familyProj f) := by
  have := hf.innerFibration
  refine (isInfinityOperad_familyProj hf).fullSubcomplex (fun x hx g hg h => ?_)
    fun n c hc hc' => ?_
  · obtain ⟨e, h₁, h₂, h₃, -, h₄⟩ := exists_inert_lift f x g hg h
    refine ⟨e, h₁, fun m hm => ?_, h₂, h₃⟩
    obtain ⟨m', hm', h'⟩ := h₄ m hm
    exact h' ▸ hx m' hm'
  · obtain ⟨x, hx, hm, he⟩ := exists_family_of_members c hc'
    choose e he using he
    refine ⟨x, fun m h => ?_, fun i => (e i).edge, hx, fun i => ⟨(e i).src_eq, (e i).tgt_eq, he i⟩⟩
    obtain ⟨i, m', hm', h'⟩ := hm m h
    exact h' ▸ hc i m' hm'

variable {B : CategoryOfBasics} (X : BManifold B)

/-- **`Mfld(B)_{/X}` is an `∞`-operad.** -/
theorem isInfinityOperad_mfldOver : IsInfinityOperad (MfldOver.proj X) :=
  (isInfinityOperad_familyProj (isRightFibration_slice X)).of_iso (mfldOverIso X)

/-- **`Disk(B)_{/X}` is an `∞`-operad.** -/
theorem isInfinityOperad_diskOver : IsInfinityOperad (DiskOver.proj X) := by
  let A : Set ((altSliceOver (Y := Δ[0]) (W := mfld B) (SSet.const X)) _⦋0⦌) :=
    {y | ((sliceToOn X).app _ y).1 ∈ IsDisk B}
  have h : IsInfinityOperad (((familiesOf _ A).preimage (mfldOverIso X).hom).ι ≫ MfldOver.proj X) :=
    (isInfinityOperad_familiesOf (isRightFibration_slice X) A).of_iso (preimageIso _ _)
  have e : DiskOver X = (familiesOf _ A).preimage (mfldOverIso X).hom := by
    ext n x
    refine forall_congr' fun v => ?_
    rw [← NatTrans.naturality_apply (mfldOverIso X).hom v.op x]
    generalize (MfldOver X).map v.op x = y
    refine (congrArg (· ∈ diskFamilies B ⊤)
      (Members.push_flatten ((mfldOverOnIso X).hom.app _ y)).symm).to_iff
  rw [DiskOver.proj, e]
  exact h

end BManifold
