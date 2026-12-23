import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.FactorizationHomology.Models.MemberSimplexSum
import Canon.FactorizationHomology.Models.MemberTransformationProj
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.PiLift

/-!
# The Segal condition for finite families of manifolds

For every `m` the fibre of `MfldOp n` over the pointed set `⟨m⟩` is isomorphic to the `m`-fold
product of the fibre over `⟨1⟩`, by the functors that take the members of a family; these
functors are associated to the edges `ρ^i`.  The same holds for the full simplicial subset of
`MfldOp n` on the families all of whose members satisfy a given property, for instance for the
families of disjoint unions of disks.

## Main results

* `FactorizationHomology.MfldOp.segal_memberSubcomplex`: the Segal condition for the full
  simplicial subset on the families whose members satisfy `P`.
* `FactorizationHomology.MfldOp.segal_proj`: the Segal condition for `MfldOp n`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ}

open MonoidalCategory CartesianMonoidalCategory InfinityCat

variable (P : Mfld.{u} n → Prop)

/-- The inclusion of the fibre over `⟨m⟩` of the full simplicial subset on the families whose
members satisfy `P` in the fibre of `MfldOp n` over `⟨m⟩`. -/
noncomputable def memberFibreIncl (m : ℕ) :
    (fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
      fibre (proj n) (NFin.pt.{u + 1} m) :=
  SSet.Subcomplex.lift ((fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m)).ι ≫
    (memberSubcomplex P).ι) (range_le_fibre _ _ _ (by rw [Category.assoc, fibre_ι_comp]))

/-- The restriction to the families whose members satisfy `P` of the transformation to the
members of index `i`. -/
noncomputable def memberTransformationOn (m : ℕ) (i : Fin m) :
    (fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (memberSubcomplex P : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (memberFibreIncl P m ▷ Δ[1] ≫ memberTransformation m i) (by
    rintro d _ ⟨x, rfl⟩
    exact memberTransformation_app_mem P m i _ x.1.1.2)

/-- The restricted transformation to the members of index `i`, followed by the inclusion, is
the transformation on `MfldOp n`. -/
theorem memberTransformationOn_ι (m : ℕ) (i : Fin m) :
    memberTransformationOn P m i ≫ (memberSubcomplex P).ι =
      memberFibreIncl P m ▷ Δ[1] ≫ memberTransformation m i :=
  rfl

/-- The restricted transformation to the members of index `i` lies over the edge `ρ^i`. -/
theorem memberTransformationOn_comp (m : ℕ) (i : Fin m) :
    memberTransformationOn P m i ≫ (memberSubcomplex P).ι ≫ proj n =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} m i).edge := by
  rw [← Category.assoc, memberTransformationOn_ι, Category.assoc, memberTransformation_comp_proj,
    whiskerRight_snd_assoc]

/-- The restricted transformation to the members of index `i` starts at the inclusion of the
fibre. -/
theorem ι₀_comp_memberTransformationOn (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformationOn P m i =
      (fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m)).ι := by
  rw [← cancel_mono (memberSubcomplex P).ι, Category.assoc, memberTransformationOn_ι,
    SSet.ι₀_comp_assoc, ι₀_comp_memberTransformation]
  rfl

/-- The components of the restricted transformation to the members of index `i` are coCartesian
edges for the structure map of the full simplicial subset: they are coCartesian in `MfldOp n`,
and every edge of a full simplicial subset is coCartesian for the inclusion. -/
theorem isCoCartesianEdge_memberTransformationOn_component (m : ℕ) (i : Fin m)
    (k : (fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge ((memberSubcomplex P).ι ≫ proj n)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformationOn P m i)) := by
  have h := isCoCartesianEdge_memberTransformation_component (n := n) m i
    ((memberFibreIncl P m).app _ k)
  have he : (memberSubcomplex P).ι.app _
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformationOn P m i)) =
      SSet.yonedaEquiv (lift (SSet.const ((memberFibreIncl P m).app _ k)) (𝟙 Δ[1]) ≫
        memberTransformation m i) :=
    rfl
  intro N σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := h N (σ₀ ≫ (memberSubcomplex P).ι) τ (by rw [Category.assoc, hσ₀])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀, he])
  obtain ⟨σ, h₃, h₄⟩ := isCoCartesianEdge_fullSubcomplex_ι _ _ N σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

/-- The functor from the fibre over `⟨m⟩` to the fibre over `⟨1⟩` that takes the member of
index `i` of a family, on the full simplicial subset on the families whose members satisfy
`P`. -/
noncomputable def memberFunctor (m : ℕ) (i : Fin m) :
    (fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
      fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt 1) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformationOn P m i) (range_le_fibre _ _ _ (by
    rw [Category.assoc, memberTransformationOn_comp, ι₁_snd_yonedaEquiv_symm]
    exact congrArg SSet.const (NFin.rho.{u + 1} m i).tgt_eq))

/-- Taking the member of index `i` is a functor associated to the edge `ρ^i`. -/
theorem isAssociatedFunctor_memberFunctor (m : ℕ) (i : Fin m) :
    IsAssociatedFunctor ((memberSubcomplex P).ι ≫ proj n) (NFin.rho m i) (memberFunctor P m i) :=
  ⟨memberTransformationOn P m i, ⟨memberTransformationOn_comp P m i,
    isCoCartesianEdge_memberTransformationOn_component P m i⟩,
    ι₀_comp_memberTransformationOn P m i, rfl⟩

/-- A one-member family equal to a family all of whose members satisfy `P` has its member
satisfy `P`. -/
theorem Fam.of_singleObj_eq {M : Mfld.{u} n} {y : MfldOp.Fam.{u} n} (e : Fam.singleObj M = y)
    (hy : ∀ j, P (y.2 j)) : P M := by
  subst e
  exact hy 0

/-- The fibre over `⟨m⟩` is isomorphic to the `m`-fold product of the fibre over `⟨1⟩` by the
functors that take the members: a simplex over `⟨m⟩` is determined by its simplices of members,
and every family of `m` simplices over `⟨1⟩` comes from a simplex over `⟨m⟩`. -/
theorem isIso_pi_lift_memberFunctor (m : ℕ) : IsIso (Limits.Pi.lift (memberFunctor P m)) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => ?_))
    exact congrArg (fun w => w.1.1) (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1.1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    have hA : σ ∈ (memberSubcomplex P).obj d := fun v j => by
      have h1 := congrArg (fun F : EnrichedFunctor SSet.{u} (SimplicialThickening
        (ULift.{u} (Fin (d.unop.len + 1)))) (MfldOp.Fam.{u} n) => F.obj ⟨⟨v.toOrderHom 0⟩⟩)
        (hτ (Fin.cast (hσ.card ⟨v.toOrderHom 0⟩) j))
      exact Fam.of_singleObj_eq P h1 ((z _).1.2 v)
    exact ⟨⟨⟨σ, hA⟩, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (Subtype.ext (hτ i))⟩

/-- The Segal condition for the full simplicial subset of `MfldOp n` on the families all of
whose members satisfy `P`: the functors that take the members of a family are associated to the
edges `ρ^i`, and their product is an isomorphism from the fibre over `⟨m⟩` to the `m`-fold
product of the fibre over `⟨1⟩`. -/
theorem segal_memberSubcomplex (m : ℕ) :
    ∃ F : Fin m → ((fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
        fibre ((memberSubcomplex P).ι ≫ proj n) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor ((memberSubcomplex P).ι ≫ proj n) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  have h1 : SSet.InnerFibration ((memberSubcomplex P).ι ≫ proj n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  have h2 := isIso_pi_lift_memberFunctor P m
  exact ⟨memberFunctor P m, isAssociatedFunctor_memberFunctor P m, isEquivalence_of_isIso _⟩

/-- The Segal condition for `MfldOp n`: the functors that take the members of a family are
associated to the edges `ρ^i`, and their product is an equivalence from the fibre over `⟨m⟩`
to the `m`-fold product of the fibre over `⟨1⟩`. -/
theorem segal_proj (m : ℕ) :
    ∃ F : Fin m → ((fibre (proj.{u} n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
        fibre (proj n) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (proj n) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  obtain ⟨F, hF, hE⟩ := segal_memberSubcomplex (n := n) (fun _ => True) m
  have hA : memberSubcomplex (fun _ : Mfld.{u} n => True) = ⊤ := by
    ext d x
    exact ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  let t : MfldOp.{u} n ⟶ (memberSubcomplex (fun _ : Mfld.{u} n => True) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (𝟙 _) (by rw [hA]; exact le_top)
  have ht : t ≫ (memberSubcomplex (fun _ : Mfld.{u} n => True)).ι = 𝟙 _ := rfl
  have hi : IsIso t := ⟨(memberSubcomplex (fun _ : Mfld.{u} n => True)).ι, ht, by
    rw [← cancel_mono (memberSubcomplex (fun _ : Mfld.{u} n => True)).ι, Category.assoc, ht,
      Category.comp_id, Category.id_comp]⟩
  have sq : IsPullback t (proj n)
      ((memberSubcomplex (fun _ : Mfld.{u} n => True)).ι ≫ proj n) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [← Category.assoc, ht, Category.id_comp, Category.comp_id]⟩
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (fun i => NFin.rho m i)
    (fun i => NFin.rho m i) (fun _ => rfl) rfl (fun _ => rfl) F hF hE

end MfldOp

end FactorizationHomology
