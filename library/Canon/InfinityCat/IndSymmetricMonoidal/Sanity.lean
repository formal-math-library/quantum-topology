import Canon.InfinityCat.FiniteCoproducts.Sanity
import Canon.InfinityCat.IndCompletionPredicate.Sanity
import Canon.InfinityCat.IndSymmetricMonoidal
import Canon.InfinityCat.PresentablyMonoidal.Sanity
import Canon.InfinityCat.UnitAndTensor.Sanity
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.JoinFamiliesTensor
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit

/-!
# Tests for exact tensor products and symmetric monoidal Ind-completions

The meet of filters on the natural numbers is exact in each variable and does not commute with
directed least upper bounds; the maximum of natural numbers is not exact, the least element not
being preserved.  The natural numbers with the maximum have the extended natural numbers with the
maximum as symmetric monoidal Ind-completion, whose tensor product does not preserve the empty
colimit.  The natural numbers are not their own Ind-completion.
-/

namespace InfinityCat.IndSymmetricMonoidalSanity

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SymmetricMonoidalInfinityCategory

/-- A map that takes the meet with an element carries a colimit to a colimit when that meet
commutes with the least upper bound of the diagram. -/
theorem mapsToColimit_of_val_eq {L : Type} [SemilatticeInf L] [OrderTop L] {K : SSet.{0}}
    {p : K ⟶ (underlying (MeetFam.proj L) : SSet.{0})} {c : (coconeSpace p) _⦋0⦌}
    (G : (underlying (MeetFam.proj L) : SSet.{0}) ⟶ (underlying (MeetFam.proj L) : SSet.{0}))
    (a : L) (hG : ∀ x, MeetFam.val (G.app _ x) = a ⊓ MeetFam.val x)
    (ha : ∀ x, IsLUB (Set.range fun k => MeetFam.val (p.app (op ⦋0⦌) k)) x →
      IsLUB ((a ⊓ ·) '' Set.range fun k => MeetFam.val (p.app (op ⦋0⦌) k)) (a ⊓ x))
    (hc : SSet.IsColimitCocone c) : MapsToColimit G c := by
  let e := MeetFam.underlyingIso (L := L)
  rw [show G = e.hom ≫ (e.inv ≫ G ≫ e.hom) ≫ e.inv by simp]
  refine (mapsToColimit_of_isIso e.hom hc).comp fun c' hc' => MapsToColimit.comp ?_
    fun c'' hc'' => mapsToColimit_of_isIso e.inv hc''
  have hv : ∀ v : (nerve L) _⦋0⦌,
      nerveEquiv ((e.inv ≫ G ≫ e.hom).app _ v) = a ⊓ nerveEquiv v := fun v =>
    (hG (e.inv.app _ v)).trans (congrArg (a ⊓ nerveEquiv ·)
      ((e.app (op ⦋0⦌)).toEquiv.apply_symm_apply v))
  have h := ha _ ((isColimitCocone_nerve_iff_isLUB _ c').1 hc')
  rw [← Set.range_comp] at h
  rw [mapsToColimit_nerve_iff_isLUB, hv, show (fun k : K _⦋0⦌ =>
      nerveEquiv (((p ≫ e.hom) ≫ (e.inv ≫ G ≫ e.hom)).app _ k)) =
    fun k => a ⊓ nerveEquiv ((p ≫ e.hom).app (op ⦋0⦌) k) from funext fun k => hv _]
  exact h

/-- In a bounded distributive lattice the meet with an element is right exact. -/
theorem isRightExact_of_val_eq {L : Type} [DistribLattice L] [BoundedOrder L]
    (G : (underlying (MeetFam.proj L) : SSet.{0}) ⟶ (underlying (MeetFam.proj L) : SSet.{0}))
    (a : L) (hG : ∀ x, MeetFam.val (G.app _ x) = a ⊓ MeetFam.val x) : SSet.IsRightExact G := by
  intro K _ p c hc
  have := FiniteCoproductsSanity.finite_vertices K
  refine mapsToColimit_of_val_eq G a hG (fun x hx => ?_) hc
  have hlub : IsLUB (Set.range fun k => MeetFam.val (p.app (op ⦋0⦌) k))
      ((Set.finite_range fun k => MeetFam.val (p.app (op ⦋0⦌) k)).toFinset.sup id) := by
    simpa using Finset.isLUB_sup_id
      (s := (Set.finite_range fun k => MeetFam.val (p.app (op ⦋0⦌) k)).toFinset)
  rw [hx.unique hlub, Finset.sup_inf_distrib_left]
  classical
  have h2 := Finset.isLUB_sup_id
    (s := (Set.finite_range fun k => MeetFam.val (p.app (op ⦋0⦌) k)).toFinset.image (a ⊓ ·))
  simpa [Finset.sup_image] using h2

/-- The meet of filters on the natural numbers is exact in each variable and the meet with the
cofinite filter does not preserve filtered colimits. -/
theorem hasExactTensorProduct_and_not_preservesFilteredColimits_filters :
    (of (MeetFam.proj (Filter (ULift.{0} ℕ)))).HasExactTensorProduct ∧
      ¬ ∀ T, (of (MeetFam.proj (Filter (ULift.{0} ℕ)))).IsTensorProduct T → ∀ x,
        PreservesFilteredColimits.{1} (lift (𝟙 _) (SSet.const x) ≫ T) ∧
          PreservesFilteredColimits.{1} (lift (SSet.const x) (𝟙 _) ≫ T) := by
  refine ⟨fun T hT x => ⟨isRightExact_of_val_eq _ (MeetFam.val x) fun c => ?_,
    isRightExact_of_val_eq _ (MeetFam.val x) fun c => ?_⟩, fun h => ?_⟩
  · refine Eq.trans ?_
      ((PresentablyMonoidalSanity.val_app_of_isTensorProduct hT c x).trans (inf_comm _ _))
    exact congrArg (fun v => MeetFam.val (T.app _ (c, v))) (const_app_vertex x c)
  · refine Eq.trans ?_ (PresentablyMonoidalSanity.val_app_of_isTensorProduct hT x c)
    exact congrArg (fun v => MeetFam.val (T.app _ (v, c))) (const_app_vertex x c)
  obtain ⟨T, hT⟩ := exists_isTensorProduct (of (MeetFam.proj (Filter (ULift.{0} ℕ))))
  let e := MeetFam.underlyingIso (L := Filter (ULift.{0} ℕ))
  let b := e.inv.app (op ⦋0⦌) (nerveEquiv.symm (Filter.cofinite : Filter (ULift.{0} ℕ)))
  have hval : ∀ v, MeetFam.val (e.inv.app (op ⦋0⦌) v) = nerveEquiv v := fun v =>
    congrArg nerveEquiv ((e.app (op ⦋0⦌)).toEquiv.apply_symm_apply v)
  let p := nerveMap (MeetFam.monotone_principal_initial.{0}).functor
  obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff p).2 ⟨_, isLUB_sSup _⟩
  have hp := (((h T hT b).2).iso_comp_iso e.symm e) (nerve ℕ) (fun _ => inferInstance) p c
    NerveCompact.isCardinalFiltered_nerve_nat hc
  have hlub := (isColimitCocone_nerve_iff_isLUB _ c).1 hc
  rw [mapsToColimit_nerve_iff_isLUB] at hp
  have hv : ∀ v : (nerve (Filter (ULift.{0} ℕ))) _⦋0⦌,
      nerveEquiv ((e.symm.hom ≫ (lift (SSet.const b) (𝟙 _) ≫ T) ≫ e.hom).app _ v) =
        nerveEquiv v ⊓ Filter.cofinite := fun v =>
    ((congrArg (fun z => MeetFam.val (T.app _ (z, e.inv.app (op ⦋0⦌) v)))
      (const_app_vertex b (e.inv.app (op ⦋0⦌) v))).trans
        (PresentablyMonoidalSanity.val_app_of_isTensorProduct hT b _)).trans
      ((congrArg₂ (· ⊓ ·) ((hval _).trans (Equiv.apply_symm_apply _ _)) (hval v)).trans
        (inf_comm _ _))
  rw [hv, show (fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv ((p ≫ e.symm.hom ≫
      (lift (SSet.const b) (𝟙 _) ≫ T) ≫ e.hom).app _ k)) =
    fun k => Filter.principal (Set.ofPred fun m : ULift.{0} ℕ => m.down ≤ nerveEquiv k) ⊓
      Filter.cofinite from funext fun k => hv (p.app _ k)] at hp
  have hs : Set.range (fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv (p.app _ k)) =
      Set.range fun n : ℕ =>
        Filter.principal (Set.ofPred fun m : ULift.{0} ℕ => m.down ≤ n) :=
    (nerveEquiv (C := ℕ)).surjective.range_comp
      fun n : ℕ => Filter.principal (Set.ofPred fun m : ULift.{0} ℕ => m.down ≤ n)
  have hr := (nerveEquiv (C := ℕ)).surjective.range_comp fun n : ℕ =>
    Filter.principal (Set.ofPred fun m : ULift.{0} ℕ => m.down ≤ n) ⊓ Filter.cofinite
  rw [Function.comp_def] at hr
  erw [hr] at hp
  rw [hs] at hlub
  refine MeetFam.iSup_principal_inf_cofinite_ne.{0} ?_
  exact (congrArg (· ⊓ Filter.cofinite) (isLUB_iSup.unique hlub)).trans (hp.unique isLUB_iSup)

/-- The maximum of natural numbers is not exact: it does not preserve the least element. -/
theorem not_hasExactTensorProduct_max :
    ¬ (of (JoinFam.proj ℕ)).HasExactTensorProduct := by
  intro h
  obtain ⟨T, hT⟩ := exists_isTensorProduct (of (JoinFam.proj ℕ))
  let e := JoinFam.underlyingIso (L := ℕ)
  let one := e.inv.app (op ⦋0⦌) (nerveEquiv.symm 1)
  have hfin := FiniteCoproductsSanity.finite_const PEmpty.{1}
  let p := DiscreteDiagram.hom (C := nerve ℕ) (S := PEmpty.{1}) PEmpty.elim
  obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff p).2
    ⟨0, by rintro _ ⟨k, -⟩; exact PEmpty.elim k, fun _ _ => Nat.zero_le _⟩
  obtain ⟨c₁, ha₁, -, hc₁⟩ := mapsToColimit_of_isIso e.inv hc
  obtain ⟨c₂, ha₂, -, hc₂⟩ := (h T hT one).2 _ _ c₁ hc₁
  obtain ⟨c₃, ha₃, -, hc₃⟩ := mapsToColimit_of_isIso e.hom hc₂
  have h0 : nerveEquiv (coconeApex c₃) ≤ 0 :=
    ((isColimitCocone_nerve_iff_isLUB _ c₃).1 hc₃).2
      (by rintro _ ⟨k, -⟩; exact PEmpty.elim k)
  rw [ha₃, ha₂, JoinFam.nerveEquiv_underlyingIso_hom] at h0
  have h1 : JoinFam.val (T.app _ (one, coconeApex c₁)) ≤ 0 :=
    le_of_eq_of_le (congrArg (fun z => JoinFam.val (T.app _ (z, coconeApex c₁)))
      (const_app_vertex one (coconeApex c₁))).symm h0
  rw [JoinFam.val_app_of_isTensorProduct hT] at h1
  have h2 : JoinFam.val one = 1 :=
    (JoinFam.val_underlyingIso_inv _).trans (Equiv.apply_symm_apply _ _)
  omega

/-- The inclusion of the natural numbers in the extended natural numbers exhibits the latter,
with the maximum, as a symmetric monoidal Ind-completion, whose tensor product does not preserve
all small colimits in each variable. -/
theorem isIndExtension_and_not_preservesColimits :
    IsIndExtension.{1} (of (JoinFam.proj ℕ)) (of (JoinFam.proj ℕ∞))
        (nerveMap (JoinFam.mapMonotone NatIndCompletion.embedding.toOrderHom)) ∧
      ¬ ∀ T, (of (JoinFam.proj ℕ∞)).IsTensorProduct T →
        PreservesColimitsInEachVariable.{1} T := by
  refine ⟨⟨(JoinFam.isSymMonFunctor_nerveMap_mapMonotone_iff _).2
    ⟨rfl, fun x y => NatIndCompletion.embedding.monotone.map_sup x y⟩,
      NatIndCompletion.isIndCompletion.of_iso JoinFam.underlyingIso.symm
        JoinFam.underlyingIso.symm (JoinFam.fibreMap_nerveMap_mapMonotone
          NatIndCompletion.embedding.toOrderHom
          (JoinFam.nerveMap_mapMonotone_comp_proj _)),
      fun T hT a => JoinFam.preservesFilteredColimits_of_isTensorProduct hT a⟩, fun h => ?_⟩
  obtain ⟨T, hT⟩ := exists_isTensorProduct (of (JoinFam.proj ℕ∞))
  let e := JoinFam.underlyingIso (L := ℕ∞)
  let one := e.inv.app (op ⦋0⦌) (nerveEquiv.symm 1)
  let p := DiscreteDiagram.hom (C := nerve ℕ∞) (S := PEmpty.{1}) PEmpty.elim
  obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff p).2 ⟨_, isLUB_sSup _⟩
  obtain ⟨c₁, ha₁, -, hc₁⟩ := mapsToColimit_of_isIso e.inv hc
  obtain ⟨c₂, ha₂, -, hc₂⟩ := (h T hT).2 one _ (fun _ => inferInstance) _ c₁ hc₁
  obtain ⟨c₃, ha₃, -, hc₃⟩ := mapsToColimit_of_isIso e.hom hc₂
  have h0 : nerveEquiv (coconeApex c₃) ≤ 0 :=
    ((isColimitCocone_nerve_iff_isLUB _ c₃).1 hc₃).2
      (by rintro _ ⟨k, -⟩; exact PEmpty.elim k)
  rw [ha₃, ha₂, JoinFam.nerveEquiv_underlyingIso_hom] at h0
  have h1 : JoinFam.val (T.app _ (one, coconeApex c₁)) ≤ 0 :=
    le_of_eq_of_le (congrArg (fun z => JoinFam.val (T.app _ (z, coconeApex c₁)))
      (const_app_vertex one (coconeApex c₁))).symm h0
  rw [JoinFam.val_app_of_isTensorProduct hT] at h1
  have h2 : JoinFam.val one = 1 :=
    (JoinFam.val_underlyingIso_inv _).trans (Equiv.apply_symm_apply _ _)
  exact absurd (h2.symm.trans_le (le_sup_left.trans h1)) (by simp)

/-- The natural numbers with the maximum are not their own Ind-completion, although the identity
is symmetric monoidal and the maximum preserves filtered colimits. -/
theorem not_isIndExtension_id_nat :
    ¬ IsIndExtension.{1} (of (JoinFam.proj ℕ)) (of (JoinFam.proj ℕ)) (𝟙 _) := by
  rintro ⟨h, hi, -⟩
  refine IndCompletionPredicateSanity.not_isIndCompletion_id_nat
    (hi.of_iso JoinFam.underlyingIso JoinFam.underlyingIso ?_)
  have hid : fibreMap (𝟙 _) h.1 (NFin.pt 1) =
      𝟙 (fibre (JoinFam.proj ℕ) (NFin.pt 1) : SSet.{0}) :=
    (cancel_mono (fibre (JoinFam.proj ℕ) (NFin.pt 1)).ι).1 (by simp [fibreMap])
  rw [hid, Category.comp_id]
  exact (Category.id_comp _).symm

end InfinityCat.IndSymmetricMonoidalSanity
