import Canon.Bridge.Proofs.InfinityCat.Presheaves.Density
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# The universal elements of a Yoneda embedding

Let `j : C ⟶ P(C)` be such that the adjoint functor classifies the twisted arrows of `C`, by an
equivalence over `Cᵒᵖ × C`.  An equivalence over the base is a weak equivalence on fibres and so
respects initial vertices.  The identity of `c` is initial among the twisted arrows with source
`c` and among those with target `c`; so its image, an arrow from the point to `(j c) c`, is
universal for the values at `c` of the presheaves `j d` and for the values of the presheaf `j c`.
Hence `j c` corepresents evaluation at `c`.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2; *Higher algebra*, Proposition 5.2.1.10.

## Main results

* `InfinityCat.IsEquivalenceOver.isWeakEquivalence_onFibre`
* `InfinityFoundations.exists_stronglyInitial_classified`: the initial element at a vertex.
* `InfinityFoundations.exists_corepresented`: `j c` corepresents evaluation at `c`.
* `InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding`: `j` is fully faithful.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace SSet.TwistedArrow

/-- The source and the target of an identity. -/
theorem twistedDiagonal_idArrow {C : SSet.{u}} (c : C _⦋0⦌) :
    C.twistedDiagonal.app (op ⦋0⦌) (idArrow c) = (opObjEquiv.symm c, c) := by
  refine Prod.ext ?_ ?_ <;>
    exact (C.map_comp_apply _ _ c).symm.trans ((congrArg (fun f ↦ C.map f c)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (C.map_id_apply _ c))

end SSet.TwistedArrow

namespace InfinityCat

variable {X Y S S' : SSet.{u}}

/-- An equivalence over a base is a weak equivalence on each fibre. -/
theorem IsEquivalenceOver.isWeakEquivalence_onFibre {q : X ⟶ S} {q' : Y ⟶ S} {e : X ⟶ Y}
    (he : IsEquivalenceOver q q' e) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre e he.1 s) := by
  obtain ⟨-, g, hg, ⟨-, H, H₀, H₁, Hf, -⟩, -, H', H₀', H₁', Hf', -⟩ := id he
  have he₁ := he.1
  have htr : ∀ {Z : SSet.{u}} (π : Z ⟶ S) (H : Z ⊗ Δ[1] ⟶ Z), H ≫ π = fst _ _ ≫ π →
      ∀ (φ ψ : pullback π s ⟶ pullback π s),
        φ ≫ pullback.fst π s = pullback.fst π s ≫ SSet.ι₀ ≫ H →
        ψ ≫ pullback.fst π s = pullback.fst π s ≫ SSet.ι₁ ≫ H →
        HigherCat.HomotopyClass.mk φ = HigherCat.HomotopyClass.mk ψ := by
    intro Z π H hπ φ ψ hφ hψ
    refine HigherCat.HomotopyClass.mk_eq_of_homotopy (SSet.Homotopy.ofCylinder
      (pullback.lift (pullback.fst π s ▷ Δ[1] ≫ H) (fst _ _ ≫ pullback.snd π s) (by
        rw [Category.assoc, hπ, whiskerRight_fst_assoc, Category.assoc, pullback.condition])) ?_ ?_)
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, hφ]
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, hψ]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (SSet.leftFibrations.onFibre g hg s) ?_ ?_
  · refine (htr q H (by rw [Hf, Category.id_comp]) _ _ ?_ ?_).symm
    · rw [H₀, Category.id_comp, Category.comp_id]
    · rw [H₁]
      simp
  · refine htr q' H' (by rw [Hf', Category.assoc, he₁, hg]) _ _ ?_ ?_
    · rw [H₀']
      simp
    · rw [H₁', Category.id_comp, Category.comp_id]

/-- Weak equivalences on fibres are kept by change of base. -/
theorem isWeakEquivalence_onFibre_of_isPullback {X' Y' : SSet.{u}} {q : X ⟶ S} {q' : Y ⟶ S}
    {e : X ⟶ Y} (he : e ≫ q' = q)
    (h : ∀ s, HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre e he s))
    {a : S' ⟶ S} {α : X' ⟶ X} {p : X' ⟶ S'} (hX : IsPullback α p q a)
    {β : Y' ⟶ Y} {p' : Y' ⟶ S'} (hY : IsPullback β p' q' a) {e' : X' ⟶ Y'}
    (he' : e' ≫ p' = p) (hβ : e' ≫ β = α ≫ e) (s : (Δ[0] : SSet.{u}) ⟶ S') :
    HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre e' he' s) := by
  have hX' := ((IsPullback.of_hasPullback p s).paste_horiz hX)
  have hY' := ((IsPullback.of_hasPullback p' s).paste_horiz hY)
  have hfac : SSet.leftFibrations.onFibre e' he' s =
      hX'.isoPullback.hom ≫ SSet.leftFibrations.onFibre e he (s ≫ a) ≫ hY'.isoPullback.inv := by
    rw [← Category.assoc, ← cancel_mono hY'.isoPullback.hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, IsPullback.isoPullback_hom_fst,
      SSet.leftFibrations.onFibre_fst, SSet.leftFibrations.onFibre_fst_assoc, hβ,
      IsPullback.isoPullback_hom_fst_assoc]
  rw [hfac]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((h (s ≫ a)).comp (HigherCat.isWeakEquivalence_of_isIso _))

namespace altSliceUnder

variable {Z : SSet.{u}} {x : S _⦋0⦌}

/-- The family of the map of a homotopy is the homotopy. -/
theorem family_mk (G : Z ⊗ Δ[1] ⟶ S) (h : ι₀ ≫ G = SSet.const x) :
    altSlice.family (mk G h) = G := by
  rw [altSlice.family_eq, mk, InfinityFoundations.lift_fatSliceUnderArrow, arrowsFamily_curry]
  simp only [← Category.assoc]
  refine (congrArg (· ≫ G) ?_).trans (Category.id_comp G)
  exact CartesianMonoidalCategory.hom_ext _ _
    (by simp [InfinityFoundations.prismUnderMap]) (by simp [InfinityFoundations.prismUnderMap])

/-- The edge of a vertex is the value there of the tautological family. -/
theorem edge_eq_eval (v : (altSliceUnder x) _⦋0⦌) :
    edge v = lift (SSet.const v) (𝟙 Δ[1]) ≫ altSlice.eval x := by
  obtain ⟨τ, h, hτ⟩ := exists_mk_eq (𝟙 (altSliceUnder x))
  have e : altSlice.eval x = τ := by
    have := family_mk τ h
    rw [hτ] at this
    refine Eq.trans ?_ this
    exact (Category.id_comp (altSlice.eval x)).symm.trans (by rw [altSlice.family, id_whiskerRight])
  rw [e, ← edge_mk τ h v, hτ]
  rfl

/-- The edge of a universal element is the arrow read off the base change of the slice. -/
theorem yonedaEquiv_edge_snd {D : SSet.{u}} (G : D ⟶ S)
    (z : (baseChange.complex (altSlice.forget (SSet.const x : Δ[0] ⟶ S)) G : SSet.{u}) _⦋0⦌) :
    SSet.yonedaEquiv (edge z.1.2) =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ altSlice.family
        ((baseChange.complex (altSlice.forget (SSet.const x : Δ[0] ⟶ S)) G).ι ≫ snd _ _)) := by
  rw [edge_eq_eval, altSlice.family, lift_whiskerRight_assoc, SSet.const_comp]
  rfl

end altSliceUnder

end InfinityCat

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} (j : C ⟶ presheaves.{w} C)

/-- The restriction of the adjoint functor to a source is the value at it. -/
theorem lift_const_adjointFunctor (x : C.op _⦋0⦌) :
    lift (SSet.const x) (𝟙 C) ≫ adjointFunctor j = j ≫ evalAt kanComplexNerve.{w} x := by
  rw [adjointFunctor, evaluation, lift_whiskerLeft_assoc, Category.id_comp, SSet.evalAt,
    comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The restriction of the adjoint functor to a target is the presheaf at it. -/
theorem lift_adjointFunctor_const (d : C _⦋0⦌) :
    lift (𝟙 C.op) (SSet.const d) ≫ adjointFunctor j = homOfVertex (j.app _ d) := by
  rw [adjointFunctor, evaluation, lift_whiskerLeft_assoc, SSet.const_comp, SSet.homOfVertex,
    MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

variable {j} {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
  (hl : SSet.leftFibrations C.twistedDiagonal)
  (hχ : IsEquivalenceOver C.twistedDiagonal (classifiedFibration.proj (adjointFunctor j)) χ)

include hl hχ in
/-- An identity that is initial among the twisted arrows over `a` gives an initial element of the
restriction of the adjoint functor along `a`. -/
theorem isStronglyInitial_classified {T : SSet.{w + 1}} (a : T ⟶ C.op ⊗ C)
    (G : T ⟶ kanComplexNerve.{w}) (hG : a ≫ adjointFunctor j = G) (t : T _⦋0⦌) (c : C _⦋0⦌)
    (hv : (t, TwistedArrow.idArrow c) ∈ (baseChange.complex C.twistedDiagonal a).obj (op ⦋0⦌))
    (hv' : IsStronglyInitial (X := baseChange.complex C.twistedDiagonal a) ⟨_, hv⟩) :
    ∃ hm : (t, (χ ≫ pullback.snd _ _).app _ (TwistedArrow.idArrow c)) ∈
        (baseChange.complex (altSlice.forget (SSet.const kanComplexNerve.point.{w} :
          (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) G).obj (op ⦋0⦌),
      IsStronglyInitial (X := baseChange.complex (altSlice.forget _) G) ⟨_, hm⟩ := by
  let π : altSliceUnder kanComplexNerve.point.{w} ⟶ kanComplexNerve.{w} :=
    pointedSpacesProjection
  have hZ := baseChange.isPullback C.twistedDiagonal a
  have hW₀ := baseChange.isPullback π G
  let cl : IsPullback (pullback.snd (adjointFunctor j) π)
      (classifiedFibration.proj (adjointFunctor j)) π (adjointFunctor j) :=
    (IsPullback.of_hasPullback _ _).flip
  obtain ⟨β, hβ₁, hβ₂⟩ : ∃ β : (baseChange.complex π G : SSet.{w + 1}) ⟶
      classifiedFibration (adjointFunctor j),
      β ≫ pullback.snd (adjointFunctor j) π = (baseChange.complex π G).ι ≫ snd _ _ ∧
        β ≫ classifiedFibration.proj (adjointFunctor j) =
          ((baseChange.complex π G).ι ≫ fst _ _) ≫ a :=
    ⟨cl.lift _ _ (by rw [hW₀.w, Category.assoc _ a, hG]), cl.lift_fst _ _ _, cl.lift_snd _ _ _⟩
  have hW : IsPullback β ((baseChange.complex π G).ι ≫ fst _ _)
      (classifiedFibration.proj (adjointFunctor j)) a := by
    refine IsPullback.of_right ?_ hβ₂ cl
    rw [hβ₁, hG]
    exact hW₀
  let e' : (baseChange.complex C.twistedDiagonal a : SSet.{w + 1}) ⟶
      (baseChange.complex π G : SSet.{w + 1}) :=
    hW.lift ((baseChange.complex C.twistedDiagonal a).ι ≫ snd _ _ ≫ χ)
      ((baseChange.complex C.twistedDiagonal a).ι ≫ fst _ _)
      (by rw [Category.assoc, Category.assoc, hχ.1, ← Category.assoc, hZ.w])
  have h₁ : e' ≫ β = ((baseChange.complex C.twistedDiagonal a).ι ≫ snd _ _) ≫ χ := by
    rw [hW.lift_fst, Category.assoc]
  have h₂ : e' ≫ (baseChange.complex π G).ι ≫ fst _ _ =
      (baseChange.complex C.twistedDiagonal a).ι ≫ fst _ _ := hW.lift_snd _ _ _
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : SSet.leftFibrations.{w + 1}.IsStableUnderBaseChange := by
    unfold SSet.leftFibrations; infer_instance
  have hA : SSet.leftFibrations ((baseChange.complex C.twistedDiagonal a).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback hZ hl
  have hB : SSet.leftFibrations ((baseChange.complex π G).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback hW₀ (altSlice.leftFibrations_forget _)
  have hi := (SSet.leftFibrations.isStronglyInitial_app_iff hA hB e' h₂
    (isWeakEquivalence_onFibre_of_isPullback hχ.1 hχ.isWeakEquivalence_onFibre hZ hW h₂ h₁)
    _).2 hv'
  have e₁ : (e'.app (op ⦋0⦌) ⟨_, hv⟩).1.1 = t :=
    congrArg (fun φ : (baseChange.complex C.twistedDiagonal a : SSet.{w + 1}) ⟶ T ↦
      φ.app (op ⦋0⦌) ⟨_, hv⟩) h₂
  have h₃ : e' ≫ (baseChange.complex π G).ι ≫ snd _ _ =
      ((baseChange.complex C.twistedDiagonal a).ι ≫ snd _ _) ≫ χ ≫ pullback.snd _ _ := by
    exact (congrArg (e' ≫ ·) hβ₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))
  have e₂ : (e'.app (op ⦋0⦌) ⟨_, hv⟩).1.2 =
      (χ ≫ pullback.snd _ _).app _ (TwistedArrow.idArrow c) :=
    congrArg (fun φ : (baseChange.complex C.twistedDiagonal a : SSet.{w + 1}) ⟶
      altSliceUnder kanComplexNerve.point.{w} ↦ φ.app (op ⦋0⦌) ⟨_, hv⟩) h₃
  have hx : (e'.app (op ⦋0⦌) ⟨_, hv⟩).1 =
      (t, (χ ≫ pullback.snd _ _).app _ (TwistedArrow.idArrow c)) := Prod.ext e₁ e₂
  obtain ⟨⟨p, hp⟩, hep⟩ : ∃ z, e'.app (op ⦋0⦌) ⟨_, hv⟩ = z := ⟨_, rfl⟩
  rw [hep] at hx hi
  subst hx
  exact ⟨hp, hi⟩

variable [Quasicategory C]

include hl hχ in
/-- The image of the identity of `x` is initial among the elements of the presheaf at `x`. -/
theorem isStronglyInitial_classified_target (x : C.op _⦋0⦌) :
    ∃ hm : (x, (χ ≫ pullback.snd _ _).app _ (TwistedArrow.idArrow (opObjEquiv x))) ∈
        (baseChange.complex (altSlice.forget
          (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}))
          (homOfVertex (j.app _ (opObjEquiv x)))).obj (op ⦋0⦌),
      IsStronglyInitial
        (X := baseChange.complex (altSlice.forget _) (homOfVertex (j.app _ (opObjEquiv x))))
        ⟨_, hm⟩ := by
  let a : C.op ⟶ C.op ⊗ C := lift (𝟙 C.op) (SSet.const (opObjEquiv x))
  have hv : (x, TwistedArrow.idArrow (opObjEquiv x)) ∈
      (baseChange.complex C.twistedDiagonal a).obj (op ⦋0⦌) :=
    Eq.symm ((TwistedArrow.twistedDiagonal_idArrow _).trans
      (Prod.ext rfl (SSet.const_app_vertex (opObjEquiv x) x).symm))
  refine isStronglyInitial_classified hl hχ a _ (lift_adjointFunctor_const j _) _ _ hv ?_
  have ha : IsPullback a (stdSimplex.isTerminalObj₀.from C.op) (snd C.op C)
      (SSet.const (opObjEquiv x)) :=
    IsPullback.mk' (by rw [lift_snd, SSet.comp_const])
      (fun Z φ φ' h _ ↦ by simpa [a] using congrArg (· ≫ fst _ _) h)
      fun Z b t h ↦ ⟨b ≫ fst _ _, CartesianMonoidalCategory.hom_ext _ _
        (by simp [a]) (by simp [a, h, SSet.comp_const]),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact TwistedArrow.isStronglyInitial_of_isPullback
    (t := stdSimplex.isTerminalObj₀.from _)
    (by simpa [stdSimplex.isTerminalObj₀.comp_from] using
      (baseChange.isPullback C.twistedDiagonal a).paste_vert ha) rfl

include hl hχ in
/-- The image of the identity of `x` is initial among the values at `x` of the presheaves of `C`. -/
theorem isStronglyInitial_classified_source (x : C.op _⦋0⦌) :
    ∃ hm : (opObjEquiv x, (χ ≫ pullback.snd _ _).app _ (TwistedArrow.idArrow (opObjEquiv x))) ∈
        (baseChange.complex (altSlice.forget
          (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}))
          (j ≫ evalAt kanComplexNerve.{w} x)).obj (op ⦋0⦌),
      IsStronglyInitial
        (X := baseChange.complex (altSlice.forget _) (j ≫ evalAt kanComplexNerve.{w} x))
        ⟨_, hm⟩ := by
  let a : C ⟶ C.op ⊗ C := lift (SSet.const x) (𝟙 C)
  have hv : (opObjEquiv x, TwistedArrow.idArrow (opObjEquiv x)) ∈
      (baseChange.complex C.twistedDiagonal a).obj (op ⦋0⦌) :=
    Eq.symm ((TwistedArrow.twistedDiagonal_idArrow _).trans
      (Prod.ext (SSet.const_app_vertex x _).symm rfl))
  refine isStronglyInitial_classified hl hχ a _ (lift_const_adjointFunctor j x) _ _ hv ?_
  have ha : IsPullback a (stdSimplex.isTerminalObj₀.from C) (fst C.op C) (SSet.const x) :=
    IsPullback.mk' (by rw [lift_fst, SSet.comp_const])
      (fun Z φ φ' h _ ↦ by simpa [a] using congrArg (· ≫ snd _ _) h)
      fun Z b t h ↦ ⟨b ≫ snd _ _, CartesianMonoidalCategory.hom_ext _ _
        (by simp [a, h, SSet.comp_const]) (by simp [a]),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact TwistedArrow.isStronglyInitial_of_isPullback_source
    (t := stdSimplex.isTerminalObj₀.from _)
    (by simpa [stdSimplex.isTerminalObj₀.comp_from] using
      (baseChange.isPullback C.twistedDiagonal a).paste_vert ha) rfl

variable (j) in
/-- For a Yoneda embedding and a vertex `x`, the image of the identity of `x` is an initial element
both of the values at `x` of the presheaves `j d` and of the values of the presheaf `j x`. -/
theorem exists_stronglyInitial_classified (hj : IsYonedaEmbedding j) (x : C.op _⦋0⦌) :
    ∃ v : (altSliceUnder kanComplexNerve.point.{w}) _⦋0⦌,
      (∃ hm : (opObjEquiv x, v) ∈ (baseChange.complex (altSlice.forget
          (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}))
          (j ≫ evalAt kanComplexNerve.{w} x)).obj (op ⦋0⦌),
        IsStronglyInitial (X := baseChange.complex (altSlice.forget _) (j ≫ evalAt _ x))
          ⟨_, hm⟩) ∧
      ∃ hm : (x, v) ∈ (baseChange.complex (altSlice.forget
          (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}))
          (homOfVertex (j.app _ (opObjEquiv x)))).obj (op ⦋0⦌),
        IsStronglyInitial
          (X := baseChange.complex (altSlice.forget _) (homOfVertex (j.app _ (opObjEquiv x))))
          ⟨_, hm⟩ := by
  obtain ⟨hl, χ, hχ⟩ := hj
  exact ⟨_, isStronglyInitial_classified_source hl hχ x,
    isStronglyInitial_classified_target hl hχ x⟩

/-- An initial element of a presheaf at `x` is a universal arrow to evaluation at `x`, given
colimits along the vertex and that weakly equivalent families of points are colimits. -/
theorem exists_universalArrow_evalAt_of_isStronglyInitial {x : C.op _⦋0⦌}
    {X : (presheaves.{w} C) _⦋0⦌} {v : (altSliceUnder kanComplexNerve.point.{w}) _⦋0⦌}
    (hm : (x, v) ∈ (baseChange.complex (altSlice.forget
        (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}))
        (homOfVertex X)).obj (op ⦋0⦌))
    (hi : IsStronglyInitial (X := baseChange.complex (altSlice.forget _) (homOfVertex X)) ⟨_, hm⟩)
    (hcol : ∀ F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w},
      KanExtensions.HasColimitsAlong (SSet.const x) F)
    (hpt : ∀ {M : SSet.{w + 1}} (k : M ⊗ Δ[1] ⟶ kanComplexNerve.{w})
      (z : kanComplexNerve.{w} _⦋0⦌)
      (θ : M ⟶ SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point z),
      MapSpace.family θ = k → HigherCat.IsWeakEquivalence θ → SSet.IsColimitCylinder k z) :
    ∃ η : SSet.Edge kanComplexNerve.point ((evalAt kanComplexNerve.{w} x).app _ X),
      altSliceUnder.edge v = SSet.yonedaEquiv.symm η.edge ∧
        IsUniversalArrow (evalAt kanComplexNerve.{w} x) η := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  let f : C.op ⟶ kanComplexNerve.{w} := homOfVertex X
  have hf : diagramVertex f = X := SSet.diagramVertex_homOfVertex_eq _
  let η₀ : SSet.Edge kanComplexNerve.point (f.app _ x) :=
    SSet.Edge.mk (SSet.yonedaEquiv (altSliceUnder.edge v))
      ((δ_yonedaEquiv_eq_app _ 1).trans (altSliceUnder.edge_app_zero v))
      (((δ_yonedaEquiv_eq_app _ 0).trans (altSliceUnder.forget_app v).symm).trans hm.symm)
  have hu₀ : IsUniversalArrow f η₀ :=
    isUniversalArrow_of_isStronglyInitial
      (baseChange.isPullback (altSlice.forget (SSet.const kanComplexNerve.point.{w} :
        (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) f) hi
      (altSliceUnder.yonedaEquiv_edge_snd f ⟨_, hm⟩)
  obtain ⟨ψ, hψ, hu⟩ := exists_universalArrow_evalAt_of_isUniversalArrow x f η₀ hu₀ hcol
    fun d θ hθ ↦ hpt _ _ θ rfl ((HigherCat.Bridge.isWeakEquivalence_iff θ).1 hθ)
  revert ψ
  rw [hf]
  exact fun ψ hψ hu ↦ ⟨ψ, by rw [hψ]; exact (SSet.yonedaEquiv.symm_apply_apply _).symm, hu⟩

/-- **The Yoneda lemma at a vertex.**  For a Yoneda embedding `j` and a vertex `x` the value
`j x`, with the image of the identity, corepresents evaluation at `x`; and among the objects of
`C` with an element of their value at `x` that image is strongly initial.  The hypotheses are
colimits along the inclusion of a vertex and that families of points which are weak equivalences
onto mapping spaces are colimits. -/
theorem exists_corepresented (hj : IsYonedaEmbedding j)
    (hcol : ∀ (x : C.op _⦋0⦌) (F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
      KanExtensions.HasColimitsAlong (SSet.const x) F)
    (hpt : ∀ {M : SSet.{w + 1}} (k : M ⊗ Δ[1] ⟶ kanComplexNerve.{w})
      (z : kanComplexNerve.{w} _⦋0⦌)
      (θ : M ⟶ SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point z),
      MapSpace.family θ = k → HigherCat.IsWeakEquivalence θ → SSet.IsColimitCylinder k z)
    (x : C.op _⦋0⦌) :
    ∃ (v : (altSliceUnder kanComplexNerve.point.{w}) _⦋0⦌)
      (hm : (opObjEquiv x, v) ∈ (baseChange.complex (altSlice.forget
          (SSet.const kanComplexNerve.point.{w} : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}))
          (j ≫ evalAt kanComplexNerve.{w} x)).obj (op ⦋0⦌)),
      IsStronglyInitial (X := baseChange.complex (altSlice.forget _) (j ≫ evalAt _ x)) ⟨_, hm⟩ ∧
      ∃ η : SSet.Edge kanComplexNerve.point ((evalAt kanComplexNerve.{w} x).app _
          (j.app _ (opObjEquiv x))),
        altSliceUnder.edge v = SSet.yonedaEquiv.symm η.edge ∧
          IsUniversalArrow (evalAt kanComplexNerve.{w} x) η := by
  obtain ⟨v, ⟨hm, hi⟩, hm', hi'⟩ := exists_stronglyInitial_classified j hj x
  exact ⟨v, hm, hi, exists_universalArrow_evalAt_of_isStronglyInitial hm' hi' (hcol x) hpt⟩

/-- A Yoneda embedding is fully faithful, given colimits along the inclusion of a vertex and that
families of points which are weak equivalences onto mapping spaces are colimits. -/
theorem isFullyFaithful_of_isYonedaEmbedding (hj : IsYonedaEmbedding j)
    (hcol : ∀ (x : C.op _⦋0⦌) (F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
      KanExtensions.HasColimitsAlong (SSet.const x) F)
    (hpt : ∀ {M : SSet.{w + 1}} (k : M ⊗ Δ[1] ⟶ kanComplexNerve.{w})
      (z : kanComplexNerve.{w} _⦋0⦌)
      (θ : M ⟶ SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point z),
      MapSpace.family θ = k → HigherCat.IsWeakEquivalence θ → SSet.IsColimitCylinder k z) :
    InfinityCat.IsFullyFaithful j := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  refine isFullyFaithful_iff.2 fun a b => ?_
  obtain ⟨v, hm, hi, η, hη, hu⟩ := exists_corepresented hj hcol hpt (opObjEquiv.symm a)
  refine IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap (η := η)
    (η' := SSet.Edge.mk η.edge η.src_eq η.tgt_eq) rfl hu ?_ b
  refine isUniversalArrow_of_isStronglyInitial (baseChange.isPullback _ (j ≫ evalAt _ _)) hi ?_
  exact ((SSet.yonedaEquiv.apply_symm_apply _).symm.trans (congrArg _ hη.symm)).trans
    (altSliceUnder.yonedaEquiv_edge_snd (j ≫ evalAt _ _) ⟨_, hm⟩)

end InfinityFoundations
