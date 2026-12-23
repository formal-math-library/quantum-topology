/-
The arrows of a slice over an edge as the maps over a point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.FibreUnit
import Canon.Bridge.Proofs.InfinityCat.CatLimits.RightFibrationKan
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FibrewiseTrivial
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsDeformation
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsPart
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.PointFibres
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SectionModel

/-!
# The arrows of a slice over an edge as the maps over a point

Let a map `η` from the maps `W ⟶ y` to a Kan complex be a fibration with a point `p`.  Over the
edge of an arrow `f : W ⟶ U`, the arrows of the slice over `y` which start over `p` and land in
given parts of the mapping objects are modelled by the maps `U ⟶ y` in the part whose composite
with `f` is over `p`.

## Main definitions and results

* `SSet.coneSlice.pointPart`: the part of the fibre over `W` with values on chains over `p`.
* `SSet.coneSlice.isWeakEquivalence_sectionModel`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon.coherentNerve (cubeSpace cubeUnit cubePart cubePartIso)

universe w v u

noncomputable section

namespace Canon.IsWeakEquivalence

/-- Restrictions of one map to parts with the same images are weak equivalences together. -/
theorem of_range_eq {K K' X X' S Z : SSet.{u}} {m : S ⟶ Z} {g : K ⟶ X} {g' : K' ⟶ X'}
    {j : K ⟶ S} {j' : K' ⟶ S} {i : X ⟶ Z} {i' : X' ⟶ Z} [Mono j] [Mono j'] [Mono i] [Mono i']
    (hj : SSet.Subcomplex.range j = SSet.Subcomplex.range j')
    (hi : SSet.Subcomplex.range i = SSet.Subcomplex.range i')
    (w : g ≫ i = j ≫ m) (w' : g' ≫ i' = j' ≫ m) (h : IsWeakEquivalence g) :
    IsWeakEquivalence g' := by
  let a : K' ≅ K := asIso (SSet.Subcomplex.toRange j') ≪≫
    eqToIso (congrArg (fun A : S.Subcomplex ↦ (A : SSet.{u})) hj.symm) ≪≫
      (asIso (SSet.Subcomplex.toRange j)).symm
  let b : X ≅ X' := asIso (SSet.Subcomplex.toRange i) ≪≫
    eqToIso (congrArg (fun A : Z.Subcomplex ↦ (A : SSet.{u})) hi) ≪≫
      (asIso (SSet.Subcomplex.toRange i')).symm
  have transport : ∀ {W : SSet.{u}} {A B : W.Subcomplex} (e : A = B),
      (eqToIso (congrArg (fun A : W.Subcomplex ↦ (A : SSet.{u})) e)).hom ≫ B.ι = A.ι := by
    rintro W A B rfl; exact Category.id_comp _
  have hinv : ∀ {W V : SSet.{u}} (k : V ⟶ W) [Mono k],
      inv (SSet.Subcomplex.toRange k) ≫ k = (SSet.Subcomplex.range k).ι := fun k _ ↦ by
    rw [IsIso.inv_comp_eq, SSet.Subcomplex.toRange_ι]
  have ha : a.hom ≫ j = j' := by
    simp only [a, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, hinv,
      transport hj.symm, SSet.Subcomplex.toRange_ι]
  have hb : b.hom ≫ i' = i := by
    simp only [b, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, hinv,
      transport hi, SSet.Subcomplex.toRange_ι]
  have e : a.hom ≫ g ≫ b.hom = g' := by
    rw [← cancel_mono i', Category.assoc, Category.assoc, hb, w, w', ← Category.assoc, ha]
  exact e ▸ (IsWeakEquivalence.of_isIso a.hom).comp (h.comp (IsWeakEquivalence.of_isIso b.hom))

end Canon.IsWeakEquivalence

namespace SSet

/-- Only arrows over one arrow of the base lie in two parts for that arrow. -/
theorem evalVertex_map_const {P A X : SSet.{u}} (π : A ⟶ X) (v : P _⦋0⦌)
    (b : ((ihom P).obj X) _⦋0⦌) {m : SimplexCategoryᵒᵖ} (σ : ((ihom P).obj A).obj m)
    (h : ((ihom P).map π).app m σ ∈ (Subcomplex.ofSimplex b).obj m) :
    π.app m ((Canon.evalVertex v A).app m σ) =
      X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op ((Canon.evalVertex v X).app _ b) := by
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.ihom_map_evalVertex π v) m)
    σ).symm.trans ?_
  refine (congrArg ((Canon.evalVertex v X).app m) hg.symm).trans
    ((NatTrans.naturality_apply (Canon.evalVertex v X) g.op b).trans ?_)
  rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)]

theorem mem_vertexFibre_iff_app_eq {E B : SSet.{u}} (q : E ⟶ B) (σ : (Δ[0] : SSet.{u}) ⟶ B)
    {m : SimplexCategoryᵒᵖ} (x : E.obj m) :
    x ∈ (vertexFibre q σ).obj m ↔
      q.app m x = B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (yonedaEquiv σ) := by
  have h : ∀ z, σ.app m z = B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (yonedaEquiv σ) :=
    fun z ↦ (congrArg (σ.app m) (eq_of_stdSimplex_zero z
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (stdSimplex.objEquiv.symm (𝟙 _))))).trans (NatTrans.naturality_apply σ _ _)
  exact ⟨fun ⟨z, hz⟩ ↦ hz.symm.trans (h z), fun hx ↦
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), (h _).trans hx.symm⟩⟩

section

variable {M₀ A S F : SSet.{u}} {j : cubeSpace M₀ ⟶ S} {η : M₀ ⟶ F} {p : F _⦋0⦌}
  {M : M₀.Subcomplex} {i : A ⟶ S}

/-- A simplex read on last vertices has values in a part exactly if it is in the part. -/
theorem cubeUnit_app_mem_cubePart_iff {m : SimplexCategoryᵒᵖ} (N : M₀.Subcomplex)
    (z : M₀.obj m) : (cubeUnit M₀).app m z ∈ (cubePart N).obj m ↔ z ∈ N.obj m := by
  refine ⟨fun h ↦ ?_, cubeUnit_app_mem_cubePart⟩
  let T : Canon.coherentNerve.Chain.{u} m.unop m :=
    { set := fun k ↦ Finset.Iic k
      monotone := fun _ _ h ↦ Finset.Iic_subset_Iic.2 h
      card_zero := by simp
      le_of_mem := fun k x hx b _ ↦
        (le_antisymm (Finset.mem_Iic.1 hx) (Fin.zero_le x)).le.trans (Fin.zero_le b) }
  have hT : ∀ k, T.top k = k := fun k ↦
    le_antisymm (Finset.mem_Iic.1 (T.top_mem k)) (T.le_top (Finset.mem_Iic.2 le_rfl))
  refine Set.mem_of_eq_of_mem ?_ (h m T)
  show z = (yonedaEquiv.symm z).app m ((Canon.coherentNerve.lastVertex.app m.unop).app m T)
  rw [show (Canon.coherentNerve.lastVertex.app m.unop).app m T =
    stdSimplex.objEquiv.symm (𝟙 m.unop) from
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hT)))]
  exact (Equiv.apply_symm_apply (yonedaEquiv (X := M₀)) z).symm

/-- Let a simplicial set `A` be the values in a part `M` of the cube space of `M₀` and let `H` be
the values over a point of a map `η`, the part of `M` over the point being Kan.  Then `H` is Kan
and the maps over the point model it. -/
theorem isWeakEquivalence_fromPreimage_cubePart [Mono j] [Mono i]
    [KanComplex ((Subcomplex.ofSimplex p).preimage (M.ι ≫ η) : SSet.{u})]
    (hA : Subcomplex.range i = Subcomplex.range ((cubePart M).ι ≫ j))
    {H : A.Subcomplex}
    (hH : H =
      (Subcomplex.range ((cubePart ((Subcomplex.ofSimplex p).preimage η)).ι ≫ j)).preimage i)
    (e : (M : SSet.{u}) ⟶ A) (he : e ≫ i = M.ι ≫ cubeUnit M₀ ≫ j) :
    KanComplex (H : SSet.{u}) ∧
      H.preimage e = (Subcomplex.ofSimplex p).preimage (M.ι ≫ η) ∧
      Canon.IsWeakEquivalence (H.fromPreimage e) := by
  subst hH
  let N := (Subcomplex.ofSimplex p).preimage η
  let H := (Subcomplex.range ((cubePart N).ι ≫ j)).preimage i
  have hj : ∀ {m : SimplexCategoryᵒᵖ}, Function.Injective (j.app m) := fun {m} ↦
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 ‹Mono j› m)
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} (N' : M₀.Subcomplex) (c : (cubeSpace M₀).obj m),
      j.app m c ∈ (Subcomplex.range ((cubePart N').ι ≫ j)).obj m ↔ c ∈ (cubePart N').obj m :=
    fun {m} N' c ↦ ⟨fun ⟨z, hz⟩ ↦ hj hz ▸ z.2, fun h ↦ ⟨⟨c, h⟩, rfl⟩⟩
  have hX : Subcomplex.range ((cubePart (M ⊓ N)).ι ≫ j) = Subcomplex.range (H.ι ≫ i) := by
    refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨c, hc⟩, rfl⟩
      obtain ⟨z, hz⟩ := (Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj hA) m) (j.app m c)).2
        ((hmem M c).2 fun l T ↦ (hc l T).1)
      exact ⟨⟨z, show i.app m z ∈ (Subcomplex.range ((cubePart N).ι ≫ j)).obj m from
        Set.mem_of_eq_of_mem hz ((hmem N c).2 fun l T ↦ (hc l T).2)⟩, hz⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨c, hc⟩ := (Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj hA) m) _).1 ⟨z, rfl⟩
      have hN := (hmem N c.1).1 (Set.mem_of_eq_of_mem hc
        (show i.app m z ∈ (Subcomplex.range ((cubePart N).ι ≫ j)).obj m from hz))
      exact ⟨⟨c.1, fun l T ↦ ⟨c.2 l T, hN l T⟩⟩, hc⟩
  let J : ((Subcomplex.ofSimplex p).preimage (M.ι ≫ η) : SSet.{u}) ⟶
      ((M ⊓ N : M₀.Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (((Subcomplex.ofSimplex p).preimage (M.ι ≫ η)).ι ≫ M.ι) (by
      rintro m - ⟨z, rfl⟩
      exact ⟨z.1.2, z.2⟩)
  have : IsIso J := ⟨Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (by
      rintro m - ⟨z, rfl⟩
      exact z.2.2), SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl,
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  have : KanComplex ((M ⊓ N : M₀.Subcomplex) : SSet.{u}) := Canon.kanComplex_of_iso (asIso J)
  have hpre : H.preimage e = (Subcomplex.ofSimplex p).preimage (M.ι ≫ η) := by
    refine Subfunctor.ext (funext fun m ↦ Set.ext fun z ↦ ?_)
    show i.app m (e.app m z) ∈ (Subcomplex.range ((cubePart N).ι ≫ j)).obj m ↔ _
    rw [show i.app m (e.app m z) = j.app m ((cubeUnit M₀).app m z.1) from
      ConcreteCategory.congr_hom (NatTrans.congr_app he m) z, hmem, cubeUnit_app_mem_cubePart_iff]
    rfl
  let g : ((M ⊓ N : M₀.Subcomplex) : SSet.{u}) ⟶ (cubePart (M ⊓ N) : SSet.{u}) :=
    cubeUnit _ ≫ (cubePartIso (M ⊓ N)).hom
  have hg : Canon.IsWeakEquivalence g :=
    Canon.coherentNerve.isWeakEquivalence_cubeUnit.comp (Canon.IsWeakEquivalence.of_isIso _)
  have hgι : g ≫ (cubePart (M ⊓ N)).ι = (M ⊓ N).ι ≫ cubeUnit M₀ := rfl
  refine ⟨?_, hpre, ?_⟩
  · have := Canon.coherentNerve.kanComplex_cubeSpace (M := ((M ⊓ N : M₀.Subcomplex) : SSet.{u}))
    have := Canon.kanComplex_of_iso (cubePartIso (M ⊓ N))
    exact Canon.kanComplex_of_iso (asIso (Subcomplex.toRange ((cubePart (M ⊓ N)).ι ≫ j)) ≪≫
      eqToIso (congrArg (fun B : S.Subcomplex ↦ (B : SSet.{u})) hX) ≪≫
      (asIso (Subcomplex.toRange (H.ι ≫ i))).symm)
  · refine Canon.IsWeakEquivalence.of_range_eq (m := cubeUnit M₀ ≫ j) (j := (M ⊓ N).ι)
      (i := (cubePart (M ⊓ N)).ι ≫ j) (j' := (H.preimage e).ι ≫ M.ι) (i' := H.ι ≫ i)
      ?_ hX ?_ ?_ hg
    · refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨⟨z, hM, hN⟩, rfl⟩
        exact ⟨⟨⟨z, hM⟩, (Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj hpre) m) _).2 hN⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩
        exact ⟨⟨z.1, z.2, (Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj hpre) m) _).1 hz⟩,
          rfl⟩
    · rw [← Category.assoc, hgι, Category.assoc]
    · rw [← Category.assoc, Subcomplex.fromPreimage_ι, Category.assoc, Category.assoc, he]

/-- A part of a simplicial set given through an isomorphism has the image of that part. -/
theorem range_ι_eq_of_iso {K Z S : SSet.{u}} (e : K ≅ Z) (i : K ⟶ S) {R : Z.Subcomplex}
    {P : S.Subcomplex} (h : ∀ m (z : K.obj m), i.app m z ∈ P.obj m ↔ e.hom.app m z ∈ R.obj m) :
    Subcomplex.range (R.ι ≫ e.inv ≫ i) = Subcomplex.range ((P.preimage i).ι ≫ i) := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨z, rfl⟩
    exact ⟨⟨e.inv.app m z.1, (h m _).2 (Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) z.1) z.2)⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨e.hom.app m z.1, (h m _).1 z.2⟩,
      congrArg (i.app m) (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) z.1)⟩

/-- The values in a part of the cube space are modelled by the part. -/
theorem isWeakEquivalence_to_cubePart [Mono j] [Mono i] [KanComplex (M : SSet.{u})]
    (hA : Subcomplex.range i = Subcomplex.range ((cubePart M).ι ≫ j))
    (e : (M : SSet.{u}) ⟶ A) (he : e ≫ i = M.ι ≫ cubeUnit M₀ ≫ j) :
    Canon.IsWeakEquivalence e := by
  let g : (M : SSet.{u}) ⟶ (cubePart M : SSet.{u}) := cubeUnit _ ≫ (cubePartIso M).hom
  refine Canon.IsWeakEquivalence.of_range_eq (m := cubeUnit M₀ ≫ j) (j := M.ι) (j' := M.ι)
    (i := (cubePart M).ι ≫ j) (i' := i) rfl hA.symm ?_ he
    (Canon.coherentNerve.isWeakEquivalence_cubeUnit.comp
      (Canon.IsWeakEquivalence.of_isIso (cubePartIso M).hom))
  rw [← Category.assoc]
  exact congrArg (· ≫ j) (rfl : g ≫ (cubePart M).ι = M.ι ≫ cubeUnit M₀)

end

section

variable {A X F M M' : SSet.{u}} {π : A ⟶ X} {σ σ' : (Δ[0] : SSet.{u}) ⟶ X}
  {b : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}

/-- Let a right fibration have its fibres over the ends of an edge modelled by `M'` and `M`, with
`μ` giving arrows over the edge, and let `H` be the part of the first fibre modelled by the
preimage of a point under a fibration on `M`.  Then the preimage of the point models the arrows
over the edge which start in `H`. -/
theorem isWeakEquivalence_lift_arrowsPart (hπ : IsRightFibration_o π) [KanComplex M]
    [KanComplex F] (h₀ : (Canon.evalVertex (intervalVertex 0) X).app _ b = yonedaEquiv σ)
    (h₁ : (Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) X).app _ b = yonedaEquiv σ')
    {eW : M ⟶ (vertexFibre π σ : SSet.{u})} (heW : Canon.IsWeakEquivalence eW)
    {eU : M' ⟶ (vertexFibre π σ' : SSet.{u})} (heU : Canon.IsWeakEquivalence eU)
    {φ : M' ⟶ M} {μ : M' ⟶ (ihom (Δ[1] : SSet.{u})).obj A}
    (hμ : μ ≫ (ihom _).map π = SSet.const b)
    (hμ₀ : μ ≫ Canon.evalVertex (intervalVertex 0) A = φ ≫ eW ≫ (vertexFibre π σ).ι)
    (hμ₁ : μ ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) A =
      eU ≫ (vertexFibre π σ').ι)
    {H : A.Subcomplex} (hH : H ≤ vertexFibre π σ)
    [KanComplex (H.preimage (vertexFibre π σ).ι : SSet.{u})]
    (hHw : Canon.IsWeakEquivalence ((H.preimage (vertexFibre π σ).ι).fromPreimage eW))
    {η : M ⟶ F} [Fibration η] [Fibration (φ ≫ η)] {p : F _⦋0⦌}
    (hη : (H.preimage (vertexFibre π σ).ι).preimage eW =
      (Subcomplex.ofSimplex p).preimage η)
    {K : M'.Subcomplex} (hK : K = (Subcomplex.ofSimplex p).preimage (φ ≫ η)) :
    ∃ k : (K : SSet.{u}) ⟶
      (arrowsPart π (intervalVertex 0) H (Subcomplex.ofSimplex b) : SSet.{u}),
      k ≫ (arrowsPart π (intervalVertex 0) H (Subcomplex.ofSimplex b)).ι = K.ι ≫ μ ∧
        Canon.IsWeakEquivalence k := by
  let B₁ := Subcomplex.ofSimplex b
  have := kanComplex_vertexFibre hπ σ
  have hB : B₁.ι = SSet.const b := Subcomplex.ofSimplex_ι b
  have hb : b ∈ B₁.obj _ := Subcomplex.mem_ofSimplex_obj b
  have hfib : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (τ : (Δ[0] : SSet.{u}) ⟶ X),
      (Canon.evalVertex v X).app _ b = yonedaEquiv τ →
      (vertexFibre π τ).ι ≫ π = SSet.const ((Canon.evalVertex v X).app _ b) := fun v τ h ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      ((mem_vertexFibre_iff_app_eq π τ x.1).1 x.2).trans
        (congrArg (X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op) h.symm)
  have hmem : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (τ : (Δ[0] : SSet.{u}) ⟶ X),
      (Canon.evalVertex v X).app _ b = yonedaEquiv τ →
      ∀ {m : SimplexCategoryᵒᵖ} (x : ((ihom (Δ[1] : SSet.{u})).obj A).obj m),
        ((ihom _).map π).app m x ∈ B₁.obj m →
          x ∈ (arrowsPart π v (vertexFibre π τ) B₁).obj m := fun v τ h m x hx ↦
    ⟨(mem_vertexFibre_iff_app_eq π τ _).2
      ((evalVertex_map_const π v b x hx).trans (congrArg (X.map _) h)), hx⟩
  let E₀ := arrowsPart π (intervalVertex 0) (vertexFibre π σ) B₁
  let E₁ := arrowsPart π (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (vertexFibre π σ') B₁
  let q : (E₀ : SSet.{u}) ⟶ (vertexFibre π σ : SSet.{u}) := arrowsPartEval π _ _ B₁
  let q₁ : (E₁ : SSet.{u}) ⟶ (vertexFibre π σ' : SSet.{u}) := arrowsPartEval π _ _ B₁
  have hq : Fibration q :=
    (isRightFibration_arrowsPartEval hπ (hfib _ σ h₀) hB hb).fibration_of_kanComplex
  have hq₁ : Canon.IsWeakEquivalence q₁ :=
    Canon.IsWeakEquivalence.of_rlp (rlp_arrowsPartEval_one hπ (hfib _ σ' h₁) hB hb)
  have hμB : ∀ {m : SimplexCategoryᵒᵖ} (z : M'.obj m),
      ((ihom _).map π).app m (μ.app m z) ∈ B₁.obj m := fun {m} z ↦
    Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hμ m) z)
      (B₁.map _ hb)
  let μ₀ : M' ⟶ (E₀ : SSet.{u}) := Subcomplex.lift μ (by
    rintro m - ⟨z, rfl⟩
    exact hmem _ σ h₀ _ (hμB z))
  let μ₁ : M' ⟶ (E₁ : SSet.{u}) := Subcomplex.lift μ (by
    rintro m - ⟨z, rfl⟩
    exact hmem _ σ' h₁ _ (hμB z))
  have hμ₁w : Canon.IsWeakEquivalence μ₁ := by
    refine (Canon.IsWeakEquivalence.comp_iff_left hq₁).1 (Eq.mp ?_ heU)
    refine congrArg Canon.IsWeakEquivalence ?_
    rw [← cancel_mono (vertexFibre π σ').ι, ← hμ₁]
    rfl
  have hμ₀w : Canon.IsWeakEquivalence μ₀ := by
    refine Canon.IsWeakEquivalence.of_range_eq (m := μ) (j := 𝟙 M') (j' := 𝟙 M') (i := E₁.ι)
      (i' := E₀.ι) rfl ?_ ?_ ?_ hμ₁w
    · refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨⟨z, hz⟩, rfl⟩
        exact ⟨⟨z, hmem _ σ h₀ z hz.2⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩
        exact ⟨⟨z, hmem _ σ' h₁ z hz.2⟩, rfl⟩
    · rw [Category.id_comp]; rfl
    · rw [Category.id_comp]; rfl
  have w : μ₀ ≫ q = φ ≫ eW := by
    rw [← cancel_mono (vertexFibre π σ).ι, Category.assoc φ, ← hμ₀]
    rfl
  let H₀ := H.preimage (vertexFibre π σ).ι
  have hweq := Canon.IsWeakEquivalence.fromPreimage_of_models heW hHw hη hμ₀w w
  have hk' : Subcomplex.range (K.ι ≫ μ) ≤ arrowsPart π (intervalVertex 0) H B₁ := by
    rintro m - ⟨z, rfl⟩
    refine ⟨?_, hμB z.1⟩
    show (μ ≫ Canon.evalVertex (intervalVertex 0) A).app m z.1 ∈ H.obj m
    rw [hμ₀]
    have hz := z.2
    subst hK
    exact (Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj hη) m) (φ.app m z.1)).2 hz
  refine ⟨Subcomplex.lift _ hk', Subcomplex.lift_ι _ _, ?_⟩
  refine Canon.IsWeakEquivalence.of_range_eq (m := μ) (j := ((H₀.preimage q).preimage μ₀).ι)
    (j' := K.ι) (i := (H₀.preimage q).ι ≫ E₀.ι)
    (i' := (arrowsPart π (intervalVertex 0) H B₁).ι) ?_ ?_ ?_ (Subcomplex.lift_ι _ hk') hweq
  · have e : ∀ {m : SimplexCategoryᵒᵖ} (z : M'.obj m),
        z ∈ ((H₀.preimage q).preimage μ₀).obj m ↔ z ∈ K.obj m := fun {m} z ↦ by
      show q.app m (μ₀.app m z) ∈ H₀.obj m ↔ _
      rw [show q.app m (μ₀.app m z) = eW.app m (φ.app m z) from
        ConcreteCategory.congr_hom (NatTrans.congr_app w m) z, hK]
      exact Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj hη) m) (φ.app m z)
    refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨⟨z, (e z).1 hz⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨⟨z, (e z).2 hz⟩, rfl⟩
  · refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨⟨z, hz⟩, hzH⟩, rfl⟩
      exact ⟨⟨z, hzH, hz.2⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨⟨⟨z, hH _ hz.1, hz.2⟩, hz.1⟩, rfl⟩
  · rw [← Category.assoc, Subcomplex.fromPreimage_ι, Category.assoc]
    rfl

end

namespace coneSlice

open overVertex (fullSlice forget)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
  {a a' : (Δ[0] : SSet.{max w v}) ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})}
  {F : SSet.{max w v}} (η : homSpace (underVertex a) y ⟶ F) (p : F _⦋0⦌)

/-- The part of the fibre over a vertex with all values on chains over a point. -/
def pointPart : (fullSlice y Q : SSet.{max w v}).Subcomplex :=
  Subcomplex.range ((cubePart ((Subcomplex.ofSimplex p).preimage η)).ι ≫
    (fullFibreCubeIso a).inv ≫ (vertexFibre (toPart (fullSlice y Q) le_rfl) a).ι)

/-- The part over a point lies over the vertex. -/
theorem pointPart_ι_toPart :
    (pointPart η p).ι ≫ toPart (fullSlice y Q) le_rfl = SSet.const (yonedaEquiv a) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain ⟨z, hz⟩ := x.2
    exact (mem_vertexFibre_iff_app_eq (toPart (fullSlice y Q) le_rfl) a x.1).1
      (hz ▸ ((fullFibreCubeIso a).inv.app _ z.1).2)

section

variable (f : point (underVertex a) ⟶ point (underVertex a'))
  (b : ((ihom (Δ[1] : SSet.{max w v})).obj
    ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})) _⦋0⦌)
  (hf : sectionVertexMap b ≫ ((SimplicialNerve C).fullSubcomplex_o Q).ι = edgeOf f)
  (P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex)

/-- A simplex of the fibre lands in the parts exactly if its values on chains are in them. -/
theorem mem_landingIn_iff (x : (Δ[0] : SSet.{max w v}) ⟶
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})) {m : SimplexCategoryᵒᵖ}
    (z : (vertexFibre (toPart (fullSlice y Q) le_rfl) x : SSet.{max w v}).obj m) :
    z.1 ∈ (landingIn (Q := Q) P).obj m ↔ (fullFibreCubeIso x).hom.app m z ∈
      (cubePart (upPart.{w} (P (point (underVertex x))))).obj m := by
  have h := Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj
    (fibreFamily_landingIn (T := (Δ[0] : SSet.{max w v})) x (fun _ ↦ P)
      (stdSimplex.obj₀Equiv.symm 0))) m) z
  exact h

/-- The simplices of the fibre landing in parts are the values on chains in them. -/
theorem range_landingFibre (x : (Δ[0] : SSet.{max w v}) ⟶
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})) :
    Subcomplex.range ((vertexFibre ((landingIn (Q := Q) P).ι ≫ toPart (fullSlice y Q) le_rfl) x).ι ≫
        (landingIn (Q := Q) P).ι) =
      Subcomplex.range ((cubePart (upPart.{w} (P (point (underVertex x))))).ι ≫
        (fullFibreCubeIso x).inv ≫ (vertexFibre (toPart (fullSlice y Q) le_rfl) x).ι) := by
  refine Eq.trans ?_ (range_ι_eq_of_iso (fullFibreCubeIso x)
    (vertexFibre (toPart (fullSlice y Q) le_rfl) x).ι
    (fun _ z ↦ mem_landingIn_iff P x z)).symm
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun z ↦ ⟨?_, ?_⟩)
  · rintro ⟨w, rfl⟩
    exact ⟨⟨⟨w.1.1, w.2⟩, w.1.2⟩, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨⟨⟨w.1.1, w.2⟩, w.1.2⟩, rfl⟩

/-- A map of the part, as a simplex of the fibre landing in the parts. -/
theorem exists_landingFibre_lift (x : (Δ[0] : SSet.{max w v}) ⟶
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})) :
    ∃ e : (upPart.{w} (P (point (underVertex x))) : SSet.{max w v}) ⟶
        (vertexFibre ((landingIn (Q := Q) P).ι ≫ toPart (fullSlice y Q) le_rfl) x :
          SSet.{max w v}),
      e ≫ (vertexFibre ((landingIn (Q := Q) P).ι ≫ toPart (fullSlice y Q) le_rfl) x).ι ≫
          (landingIn (Q := Q) P).ι =
        (upPart.{w} (P (point (underVertex x)))).ι ≫ fibreUnit x ≫
          (vertexFibre (toPart (fullSlice y Q) le_rfl) x).ι := by
  let g := (upPart.{w} (P (point (underVertex x)))).ι ≫ fibreUnit x ≫
    (vertexFibre (toPart (fullSlice y Q) le_rfl) x).ι
  let i := (vertexFibre ((landingIn (Q := Q) P).ι ≫ toPart (fullSlice y Q) le_rfl) x).ι ≫
    (landingIn (Q := Q) P).ι
  have hg : Subcomplex.range g ≤ Subcomplex.range i := by
    rw [range_landingFibre]
    rintro m - ⟨z, rfl⟩
    exact ⟨⟨(cubeUnit _).app m z.1, (cubeUnit_app_mem_cubePart_iff _ z.1).2 z.2⟩, rfl⟩
  refine ⟨Subcomplex.lift g hg ≫ inv (Subcomplex.toRange i), ?_⟩
  rw [Category.assoc, show inv (Subcomplex.toRange i) ≫ i = (Subcomplex.range i).ι from
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι i).symm, Subcomplex.lift_ι]

include hf in
/-- Over the edge of an arrow, the maps into the vertex in the parts over a point model the arrows
which start over the point and land in the parts. -/
theorem isWeakEquivalence_sectionModel (hπ : IsRightFibration_o
      ((landingIn (Q := Q) P).ι ≫ toPart (fullSlice y Q) le_rfl))
    (hP : ∀ {L} (g : (SimplicialCategory.sHom (point (underVertex a')) (point y)).obj L),
      g ∈ (P _).obj L → sComp (constSimplex f L) g ∈ (P _).obj L)
    [KanComplex (upPart.{w} (P (point (underVertex a))) : SSet.{max w v})]
    [KanComplex (upPart.{w} (P (point (underVertex a'))) : SSet.{max w v})]
    {F' : SSet.{max w v}} [KanComplex F']
    {η' : (upPart.{w} (P (point (underVertex a))) : SSet.{max w v}) ⟶ F'} {p' : F' _⦋0⦌}
    (hη' : (Subcomplex.ofSimplex p').preimage η' =
      (Subcomplex.ofSimplex p).preimage ((upPart.{w} (P (point (underVertex a)))).ι ≫ η))
    [Fibration η']
    {φ : (upPart.{w} (P (point (underVertex a'))) : SSet.{max w v}) ⟶
      (upPart.{w} (P (point (underVertex a))) : SSet.{max w v})}
    (hφ : φ ≫ (upPart.{w} (P (point (underVertex a)))).ι =
      (upPart.{w} (P (point (underVertex a')))).ι ≫ precompHom f y)
    [Fibration (φ ≫ η')]
    (h₀ : (Canon.evalVertex (intervalVertex 0) _).app _ b = yonedaEquiv a)
    (h₁ : (Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _).app _ b = yonedaEquiv a')
    (k : ((((Subcomplex.ofSimplex p).preimage (precompHom f y ≫ η) ⊓
        upPart.{w} (P (point (underVertex a')))) : (homSpace (underVertex a') y).Subcomplex) :
          SSet.{max w v}) ⟶
      ((arrowsPart (toPart (fullSlice y Q) le_rfl) (intervalVertex 0) (pointPart η p)
          (Subcomplex.ofSimplex b) ⊓
        Subcomplex.range ((ihom (Δ[1] : SSet.{max w v})).map (landingIn (Q := Q) P).ι) :
          ((ihom (Δ[1] : SSet.{max w v})).obj (fullSlice y Q : SSet.{max w v})).Subcomplex) :
            SSet.{max w v}))
    (hk : k ≫ Subfunctor.ι _ = Subfunctor.ι _ ≫ sectionModel f b hf) :
    Canon.IsWeakEquivalence k := by
  let L := landingIn (y := y) (Q := Q) P
  let π := toPart (fullSlice y Q) le_rfl
  let M := upPart.{w} (P (point (underVertex a)))
  let M' := upPart.{w} (P (point (underVertex a')))
  let j := (fullFibreCubeIso (y := y) a).inv ≫ (vertexFibre π a).ι
  let j' := (fullFibreCubeIso (y := y) a').inv ≫ (vertexFibre π a').ι
  obtain ⟨eW, heW⟩ := exists_landingFibre_lift (y := y) P a
  obtain ⟨eU, heU⟩ := exists_landingFibre_lift (y := y) P a'
  have hmem : Subcomplex.range (((Δ[1] : SSet.{max w v}) ◁ M'.ι) ≫
      uncurry (sectionModel f b hf)) ≤ L := by
    rw [sectionModel, uncurry_curry]
    rintro m - ⟨z, rfl⟩
    exact backSimplex_mem_landing f hP z.1 ((cubeUnit _).app m z.2.1)
      ((cubeUnit_app_mem_cubePart_iff _ z.2.1).2 z.2.2)
  let μ : (M' : SSet.{max w v}) ⟶ (ihom (Δ[1] : SSet.{max w v})).obj (L : SSet.{max w v}) :=
    curry (Subcomplex.lift _ hmem)
  have hμL : μ ≫ (ihom _).map L.ι = M'.ι ≫ sectionModel f b hf := by
    refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, Subcomplex.lift_ι]
  have hμ : μ ≫ (ihom _).map (L.ι ≫ π) = SSet.const b := by
    rw [Functor.map_comp, reassoc_of% hμL, sectionModel_map, comp_const]
  have hμ₀ : μ ≫ Canon.evalVertex (intervalVertex 0) _ =
      φ ≫ eW ≫ (vertexFibre (L.ι ≫ π) a).ι := by
    rw [← cancel_mono L.ι, Category.assoc, ← Canon.ihom_map_evalVertex, reassoc_of% hμL,
      sectionModel_zero, Category.assoc φ, Category.assoc, heW, reassoc_of% hφ]
  have hμ₁ : μ ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _ =
      eU ≫ (vertexFibre (L.ι ≫ π) a').ι := by
    rw [← cancel_mono L.ι, Category.assoc, ← Canon.ihom_map_evalVertex, reassoc_of% hμL,
      sectionModel_one, Category.assoc, heU]
  have hH : (pointPart η p).preimage L.ι ≤ vertexFibre (L.ι ≫ π) a := fun m z hz ↦
    (mem_vertexFibre_iff_app_eq (L.ι ≫ π) a z).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pointPart_ι_toPart η p) m) ⟨_, hz⟩)
  have : KanComplex ((Subcomplex.ofSimplex p).preimage (M.ι ≫ η) : SSet.{max w v}) :=
    hη' ▸ Canon.kanComplex_preimage_ofSimplex η' p'
  obtain ⟨hKan, hpre, hHw⟩ := isWeakEquivalence_fromPreimage_cubePart (j := j)
    (i := (vertexFibre (L.ι ≫ π) a).ι ≫ L.ι) (η := η) (p := p) (range_landingFibre P a)
    (H := ((pointPart η p).preimage L.ι).preimage (vertexFibre (L.ι ≫ π) a).ι) rfl eW heW
  have heWw := isWeakEquivalence_to_cubePart (j := j)
    (i := (vertexFibre (L.ι ≫ π) a).ι ≫ L.ι) (range_landingFibre P a) eW heW
  have heUw := isWeakEquivalence_to_cubePart (j := j')
    (i := (vertexFibre (L.ι ≫ π) a').ι ≫ L.ι) (range_landingFibre P a') eU heU
  have hK' : (Subcomplex.ofSimplex p').preimage (φ ≫ η') =
      (Subcomplex.ofSimplex p).preimage (M'.ι ≫ precompHom f y ≫ η) := by
    rw [← reassoc_of% hφ]
    exact congrArg (fun N : (M : SSet.{max w v}).Subcomplex ↦ N.preimage φ) hη'
  let K' := (Subcomplex.ofSimplex p).preimage (M'.ι ≫ precompHom f y ≫ η)
  let D := arrowsPart (L.ι ≫ π) (intervalVertex 0) ((pointPart η p).preimage L.ι)
    (Subcomplex.ofSimplex b)
  obtain ⟨k', hk', h⟩ := isWeakEquivalence_lift_arrowsPart hπ h₀ h₁ heWw heUw hμ hμ₀ hμ₁ hH
    hHw (hpre.trans hη'.symm) (K := K') hK'.symm
  refine Canon.IsWeakEquivalence.of_range_eq (m := sectionModel f b hf) (j := K'.ι ≫ M'.ι)
    (j' := Subfunctor.ι _) (i := D.ι ≫ (ihom (Δ[1] : SSet.{max w v})).map L.ι)
    (i' := Subfunctor.ι _) ?_ ?_ ?_ hk h
  · refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨⟨z.1, hz, z.2⟩, rfl⟩
    · rintro ⟨⟨z, hzK, hzM⟩, rfl⟩
      exact ⟨⟨⟨z, hzM⟩, hzK⟩, rfl⟩
  · refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨z, hzH, hzB⟩, rfl⟩
      refine ⟨⟨_, ⟨?_, ?_⟩, z, rfl⟩, rfl⟩
      · show ((ihom _).map L.ι ≫ Canon.evalVertex (intervalVertex 0) _).app m z ∈
          (pointPart η p).obj m
        rw [Canon.ihom_map_evalVertex]
        exact hzH
      · show ((ihom _).map L.ι ≫ (ihom _).map π).app m z ∈ (Subcomplex.ofSimplex b).obj m
        rw [← Functor.map_comp]
        exact hzB
    · rintro ⟨⟨-, ⟨hzH, hzB⟩, z, rfl⟩, rfl⟩
      refine ⟨⟨z, ?_, ?_⟩, rfl⟩
      · show (Canon.evalVertex (intervalVertex 0) _ ≫ L.ι).app m z ∈ (pointPart η p).obj m
        rw [← Canon.ihom_map_evalVertex]
        exact hzH
      · show ((ihom _).map (L.ι ≫ π)).app m z ∈ (Subcomplex.ofSimplex b).obj m
        rw [Functor.map_comp]
        exact hzB
  · rw [← Category.assoc, hk', Category.assoc, hμL, ← Category.assoc]

end

end coneSlice

end SSet
