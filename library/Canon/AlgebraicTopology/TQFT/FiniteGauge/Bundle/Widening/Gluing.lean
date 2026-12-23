import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle


noncomputable section

namespace FiniteGaugeBundleWidening.GluingProbe

open CategoryTheory MulOpposite Topology PrincipalBundle

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

variable (G) in
abbrev trivialBundle (M : Type) [TopologicalSpace M] : PrincipalBundle.{0} G M :=
  letI : MulAction Gᵐᵒᵖ (M × G) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Gᵐᵒᵖ (M × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
  { E := M × G
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (M × G)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

variable (G) in
def cutMap₁ : BundleMap (trivialBundle G Unit)
    ((restrictFunctor (F := G) (Set.univ : Set Bool)).core.obj ⟨trivialBundle G Bool⟩).of :=
  ⟨⟨fun q => ⟨(false, q.2), trivial⟩, by fun_prop⟩, ContinuousMap.const Unit ⟨false, trivial⟩,
    fun _ => rfl, fun _ _ => rfl⟩

variable (G) in
def cutMap₂ : BundleMap (trivialBundle G Unit)
    ((restrictFunctor (F := G) (Set.univ : Set Bool)).core.obj ⟨trivialBundle G Bool⟩).of :=
  ⟨⟨fun q => ⟨(true, q.2), trivial⟩, by fun_prop⟩, ContinuousMap.const Unit ⟨true, trivial⟩,
    fun _ => rfl, fun _ _ => rfl⟩

variable (G) in
theorem isCutGluing_bool_unit :
    IsCutGluing (ContinuousMap.const Bool ()) (cutMap₁ G) (cutMap₂ G) := by
  refine ⟨inferInstance, isClosed_univ,
    .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun _ _ _ => rfl)
      (fun _ _ => isOpen_discrete _),
    .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun _ _ _ => rfl)
      (fun _ _ => isOpen_discrete _), ?_, ?_,
    IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) (ContinuousMap.continuous _)
      (fun _ => ⟨false, rfl⟩), ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact Bool.noConfusion (congrArg Subtype.val h)
  · ext ⟨x, hx⟩
    cases x
    · exact iff_of_true (Or.inl ⟨(), rfl⟩) trivial
    · exact iff_of_true (Or.inr ⟨(), rfl⟩) trivial
  · intro x x'
    refine iff_of_true rfl ?_
    cases x <;> cases x'
    · exact Or.inl rfl
    · exact Or.inr ⟨(), Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨(), Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl

theorem exists_proj_eq {K B : Type} [Group K] [TopologicalSpace K] [TopologicalSpace B]
    (P : PrincipalBundle.{0} K B) (b : B) : ∃ p, P.proj p = b := by
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩

theorem proj_injective_unit {B : Type} [TopologicalSpace B] (P : PrincipalBundle.{0} Unit B) :
    Function.Injective P.proj := by
  intro p p' h
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have hp' : p' ∈ e.source := e.mem_source.2 (h ▸ hb)
  exact e.toOpenPartialHomeomorph.injOn hp hp'
    (Prod.ext ((e.coe_fst hp).trans (h.trans (e.coe_fst hp').symm)) (Subsingleton.elim _ _))

theorem bool_pair {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  revert a b c d; decide

theorem gluingRelOnCut_total_bool_unit (Q : PrincipalBundle.{0} Unit Unit)
    (Q₂ : Bun Unit (Set.univ : Set Bool)) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (hcut : IsCutGluing (ContinuousMap.const Bool ()) ι₁ ι₂)
    (a : Quotient (isIsomorphicSetoid (BunRel Unit Set.univ Q₂))) :
    ∃ b, GluingRelOnCut hcut a b := by
  induction a using Quotient.inductionOn with | h x => ?_
  obtain ⟨-, -, -, -, hdisj, -⟩ := hcut
  let P : Bun Unit Unit := ⟨trivialBundle Unit Unit⟩
  let Φ : BundleMap x.left.of P.of :=
    ⟨⟨fun _ => ((), 1), continuous_const⟩, ContinuousMap.const Bool (), fun _ => rfl,
      fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨Quotient.mk _ P, x, P, Φ, rfl, rfl, rfl, ?_, fun p p' => ?_⟩
  · obtain ⟨p, -⟩ := exists_proj_eq x.left.of false
    exact IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) Φ.toFun.continuous
      (fun _ => ⟨p, Subsingleton.elim _ _⟩)
  refine iff_of_true (Subsingleton.elim _ _) ?_
  by_cases hpp : x.left.of.proj p = x.left.of.proj p'
  · exact Or.inl (proj_injective_unit _ hpp)
  obtain ⟨q, -⟩ := exists_proj_eq Q ()
  have hproj (ι : BundleMap Q Q₂.of) :
      x.left.of.proj (Hom.toFun x.hom.iso.inv (ι.toFun q)).1 = (ι.baseMap (Q.proj q)).1 :=
    congrArg Subtype.val ((Hom.proj_comp x.hom.iso.inv (ι.toFun q)).trans (ι.proj_comp q))
  have hne : (ι₁.baseMap (Q.proj q)).1 ≠ (ι₂.baseMap (Q.proj q)).1 := fun h =>
    Set.disjoint_left.1 hdisj ⟨_, rfl⟩ ⟨Q.proj q, (Subtype.ext h).symm⟩
  refine Or.inr ⟨q, ?_⟩
  rcases bool_pair hpp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨proj_injective_unit _ (h1.trans (hproj ι₁).symm),
      proj_injective_unit _ (h2.trans (hproj ι₂).symm)⟩
  · exact Or.inr ⟨proj_injective_unit _ (h1.trans (hproj ι₂).symm),
      proj_injective_unit _ (h2.trans (hproj ι₁).symm)⟩

theorem interior_range_nonempty :
    (interior (Set.range fun n : Unit =>
      ContinuousMap.const Bool () ((cutMap₁ G).baseMap n).1)).Nonempty :=
  ⟨(), by rw [(isOpen_discrete _).interior_eq]; exact ⟨(), rfl⟩⟩

theorem gluing_point_cut_into_two :
    IsCutGluing (ContinuousMap.const Bool ()) (cutMap₁ Unit) (cutMap₂ Unit) ∧
      (∀ a, ∃ b, GluingRelOnCut (isCutGluing_bool_unit Unit) a b) ∧
      (interior (Set.range fun n : Unit =>
        ContinuousMap.const Bool () ((cutMap₁ Unit).baseMap n).1)).Nonempty :=
  ⟨isCutGluing_bool_unit Unit, gluingRelOnCut_total_bool_unit _ _ _ _ _,
    interior_range_nonempty⟩

end FiniteGaugeBundleWidening.GluingProbe
