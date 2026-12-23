import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# Transport between the slices of a coCartesian fibration over a product

A coCartesian fibration over `S ⊗ K` restricts to the slices `S × {k}` at the vertices `k` of `K`.
Transport along `S × a`, for an edge `a` of `K`, gives maps over `S` between these restrictions.
They preserve coCartesian edges, are the associated functors on fibres and compose along the
triangles of `K` up to natural equivalence over `S`.

## Main results

* `InfinityCat.exists_sliceTransport`: the transport along an edge.
* `InfinityCat.natEquiv_sliceTransport_fibre`: its maps of fibres.
* `InfinityCat.areNaturallyEquivalentOver_sliceTransport_comp`: the transports along the sides of
  a triangle.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {S K Y : SSet.{u}} {k l m : K _⦋0⦌}

/-- The slice of a product at a vertex of the second factor. -/
abbrev productSlice (S : SSet.{u}) (k : K _⦋0⦌) : S ⟶ S ⊗ K :=
  lift (𝟙 S) (SSet.const k)

/-- The product of `S` with an edge. -/
abbrev productSliceCylinder (S : SSet.{u}) (a : Edge k l) : S ⊗ Δ[1] ⟶ S ⊗ K :=
  S ◁ yonedaEquiv.symm a.edge

/-- A product with an edge starts at the slice at its source. -/
theorem ι₀_productSliceCylinder (S : SSet.{u}) (a : Edge k l) :
    ι₀ ≫ productSliceCylinder S a = productSlice S k := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc, ι₀_snd, const_comp,
    yonedaEquiv_symm_app_zero, a.src_eq]

/-- A product with an edge ends at the slice at its target. -/
theorem ι₁_productSliceCylinder (S : SSet.{u}) (a : Edge k l) :
    ι₁ ≫ productSliceCylinder S a = productSlice S l := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc, ι₁_snd, const_comp,
    yonedaEquiv_symm_app_one, a.tgt_eq]

/-- The edge of a product over a vertex of the first factor and along an edge of the second. -/
def productSliceEdge (s : S _⦋0⦌) (a : Edge k l) :
    Edge (X := (S ⊗ K : SSet.{u})) ((productSlice S k).app _ s)
      ((productSlice S l).app _ s) :=
  Edge.mk (S.σ 0 s, a.edge)
    (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) s)
      (a.src_eq.trans (const_app_zero k s).symm))
    (Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 1)) s)
      (a.tgt_eq.trans (const_app_zero l s).symm))

variable {r : Y ⟶ S ⊗ K} {W₀ W₁ W₂ : SSet.{u}} {t₀ : W₀ ⟶ Y} {q₀ : W₀ ⟶ S} {t₁ : W₁ ⟶ Y}
  {q₁ : W₁ ⟶ S} {t₂ : W₂ ⟶ Y} {q₂ : W₂ ⟶ S}

/-- A map `T` between the restrictions to two slices is a transport along an edge `a`: it lies
over `S` and is the end of a homotopy with coCartesian components over the product with `a`. -/
structure IsSliceTransport (r : Y ⟶ S ⊗ K) (a : Edge k l) (t₀ : W₀ ⟶ Y) (q₀ : W₀ ⟶ S)
    (t₁ : W₁ ⟶ Y) (q₁ : W₁ ⟶ S) (T : W₀ ⟶ W₁) : Prop where
  /-- The transport lies over `S`. -/
  comp_eq : T ≫ q₁ = q₀
  /-- The homotopy. -/
  exists_homotopy : ∃ h : W₀ ⊗ Δ[1] ⟶ Y, h ≫ r = q₀ ▷ Δ[1] ≫ productSliceCylinder S a ∧
    ι₀ ≫ h = t₀ ∧ ι₁ ≫ h = T ≫ t₁ ∧
    ∀ x, IsCoCartesianEdge r (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))

/-- **Transport along an edge of the parameters exists, and preserves coCartesian edges.** -/
theorem exists_sliceTransport [Quasicategory S] (hr : IsCoCartesianFibration r)
    (sq₀ : IsPullback t₀ q₀ r (productSlice S k))
    (sq₁ : IsPullback t₁ q₁ r (productSlice S l)) (a : Edge k l) :
    ∃ T : W₀ ⟶ W₁, IsSliceTransport r a t₀ q₀ t₁ q₁ T ∧
      ∀ e, IsCoCartesianEdge q₀ e → IsCoCartesianEdge q₁ (T.app _ e) := by
  obtain ⟨h, hhr, hh₀, hhc⟩ := hr.exists_coCartesian_homotopy t₀
    (q₀ ▷ Δ[1] ≫ productSliceCylinder S a)
    (by rw [ι₀_comp_assoc, ι₀_productSliceCylinder, sq₀.w])
  have hk₁ : (ι₁ ≫ h) ≫ r = q₀ ≫ productSlice S l := by
    rw [Category.assoc, hhr, ι₁_comp_assoc, ι₁_productSliceCylinder]
  refine ⟨sq₁.lift _ q₀ hk₁, ⟨sq₁.lift_snd _ _ _, h, hhr, hh₀, (sq₁.lift_fst _ _ _).symm, hhc⟩,
    fun e he => ?_⟩
  -- the homotopy over the product with the interval
  have sq := IsPullback.of_hasPullback r (productSliceCylinder S a)
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have := quasicategory_tensorObj S (Δ[1] : SSet.{u})
  let h' : W₀ ⊗ Δ[1] ⟶ pullback r (productSliceCylinder S a) := sq.lift h (q₀ ▷ Δ[1]) hhr
  have hh' : ∀ {d} (x : (W₀ ⊗ Δ[1] : SSet.{u}).obj d),
      (pullback.fst r (productSliceCylinder S a)).app d (h'.app d x) = h.app d x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hhr) _) x
  have h₁ : IsCoCartesianEdge (pullback.snd r (productSliceCylinder S a)) ((ι₁ ≫ h').app _ e) := by
    refine isCoCartesianEdge_app_end
      (Straightening.innerFibration_of_isPullback sq hr.1) h' e ?_ fun x => ?_
    · refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [NatTrans.comp_app_apply, hh']
      exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hh₀ _) e).symm ▸
        (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr sq₀ e).2 he :)
    · refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← component_comp, sq.lift_fst]
      exact hhc x
  refine IsCoCartesianEdge.of_isPullback sq₁ ?_
  rw [show t₁.app _ ((sq₁.lift (ι₁ ≫ h) q₀ hk₁).app _ e) = (ι₁ ≫ h).app _ e from
    ConcreteCategory.congr_hom (NatTrans.congr_app (sq₁.lift_fst _ _ hk₁) _) e,
    NatTrans.comp_app_apply, ← hh']
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr sq _).2 h₁

/-- On the fibres a transport along an edge of the parameters is the associated functor. -/
theorem natEquiv_sliceTransport_fibre (hr : IsCoCartesianFibration r)
    (sq₀ : IsPullback t₀ q₀ r (productSlice S k))
    (sq₁ : IsPullback t₁ q₁ r (productSlice S l)) {a : Edge k l} {T : W₀ ⟶ W₁}
    (hT : IsSliceTransport r a t₀ q₀ t₁ q₁ T) (s : S _⦋0⦌)
    (P : (fibre r ((productSlice S k).app _ s) : SSet.{u}) ⟶
      fibre r ((productSlice S l).app _ s))
    (hP : IsAssociatedFunctor r (productSliceEdge s a) P) :
    NatEquiv ((fibreIsoOfIsPullback sq₀ s).hom ≫ P)
      (fibreMap T hT.comp_eq s ≫ (fibreIsoOfIsPullback sq₁ s).hom) := by
  obtain ⟨h, hhr, hh₀, hh₁, hhc⟩ := hT.exists_homotopy
  have := (IsCoCartesianFibration.of_isPullback sq₀ hr).1
  refine Straightening.natEquiv_comp_of_transformation hr hP
    (h := (fibre q₀ s).ι ▷ Δ[1] ≫ h) ⟨?_, fun x => ?_⟩ ?_ ?_
  · rw [Category.assoc, hhr, ← comp_whiskerRight_assoc, fibre_ι_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · ext d ⟨x, j⟩
      change S.map _ s = S.map _ (S.map _ s)
      rw [← Functor.map_comp_apply]
      exact congrArg (fun g => S.map g s) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    · ext d ⟨x, j⟩
      rfl
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hhc _
  · rw [ι₀_comp_assoc, hh₀, fibreIsoOfIsPullback_hom_ι]
  · rw [ι₁_comp_assoc, hh₁, Category.assoc, fibreIsoOfIsPullback_hom_ι,
      Straightening.fibreMap_ι_assoc]

/-- **The transports along the short sides of a triangle compose to that along the long side, up
to natural equivalence over `S`.** -/
theorem areNaturallyEquivalentOver_sliceTransport_comp [Quasicategory S]
    (hr : IsCoCartesianFibration r) (sq₂ : IsPullback t₂ q₂ r (productSlice S m))
    {a : Edge k l} {b : Edge l m} {c : Edge k m} (σ : Edge.CompStruct a b c)
    {Ta : W₀ ⟶ W₁} {Tb : W₁ ⟶ W₂} {Tc : W₀ ⟶ W₂}
    (ha : IsSliceTransport r a t₀ q₀ t₁ q₁ Ta) (hb : IsSliceTransport r b t₁ q₁ t₂ q₂ Tb)
    (hc : IsSliceTransport r c t₀ q₀ t₂ q₂ Tc) :
    AreNaturallyEquivalentOver q₂ (Ta ≫ Tb) Tc := by
  obtain ⟨ha', har, ha₀, ha₁, hac⟩ := ha.exists_homotopy
  obtain ⟨hb', hbr, hb₀, hb₁, hbc⟩ := hb.exists_homotopy
  obtain ⟨hc', hcr, hc₀, hc₁, hcc⟩ := hc.exists_homotopy
  have := hr.1
  let π : W₀ ⊗ Δ[2] ⟶ S ⊗ K := q₀ ⊗ₘ yonedaEquiv.symm σ.simplex
  have hπ : ∀ (i : Fin 3) (f : K _⦋1⦌), K.δ i σ.simplex = f →
      W₀ ◁ stdSimplex.δ i ≫ π = q₀ ▷ Δ[1] ≫ S ◁ yonedaEquiv.symm f := fun i f hf => by
    rw [whiskerLeft_comp_tensorHom, ← MonoidalCategory.tensorHom_def, ← hf,
      ← stdSimplex.δ_comp_yonedaEquiv_symm]
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_prism_over ha' (Ta ▷ Δ[1] ≫ hb')
    (by rw [ha₁, ι₀_comp_assoc, hb₀]) π (by rw [har]; exact hπ 2 _ σ.d₂)
    (by rw [Category.assoc, hbr, ← comp_whiskerRight_assoc, ha.comp_eq]; exact hπ 0 _ σ.d₀)
  let h := W₀ ◁ stdSimplex.δ 1 ≫ ρ
  have hhr : h ≫ r = q₀ ▷ Δ[1] ≫ productSliceCylinder S c := by
    rw [Category.assoc, hρ]
    exact hπ 1 _ σ.d₁
  have hh₀ : ι₀ ≫ h = t₀ := by
    rw [← ha₀, ← hρ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have hh₁ : ι₁ ≫ h = Ta ≫ Tb ≫ t₂ := by
    rw [← hb₁, ← ι₁_comp_assoc, ← hρ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have hhc : ∀ x, IsCoCartesianEdge r (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) :=
    fun x => by
    let t : Y _⦋2⦌ := yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ ρ)
    have face : ∀ i : Fin 3, Y.δ i t =
        yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ W₀ ◁ stdSimplex.δ i ≫ ρ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ x i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := Straightening.isCoCartesianEdge_long hr t (by rw [face, hρ₂]; exact hac x)
      (by
        rw [face, hρ₀, lift_whiskerRight_assoc, const_comp]
        exact hbc _)
    rwa [face] at hlong
  -- compare the two homotopies over the product with the interval
  have sq := IsPullback.of_hasPullback r (productSliceCylinder S c)
  have hR := IsCoCartesianFibration.of_isPullback sq hr
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have := quasicategory_tensorObj S (Δ[1] : SSet.{u})
  obtain ⟨e, he₀, he₁, her, hei⟩ := hR.exists_invertible_between_ends
    (sq.lift h (q₀ ▷ Δ[1]) hhr) (sq.lift hc' (q₀ ▷ Δ[1]) hcr)
    (by rw [sq.lift_snd, sq.lift_snd])
    (sq.hom_ext (by simp only [Category.assoc, sq.lift_fst, hh₀, hc₀])
      (by simp only [Category.assoc, sq.lift_snd]))
    (fun x => by
      refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← component_comp, sq.lift_fst]
      exact hhc x)
    fun x => by
      refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← component_comp, sq.lift_fst]
      exact hcc x
  rw [sq.lift_snd, ι₁_comp] at her
  have hw : (e ≫ pullback.fst r (productSliceCylinder S c)) ≫ r =
      (fst W₀ Δ[1] ≫ q₀) ≫ productSlice S m := by
    rw [Category.assoc, sq.w, reassoc_of% her, ι₁_productSliceCylinder, Category.assoc]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    (IsCoCartesianFibration.of_isPullback sq₂ hr)).2 ⟨sq₂.lift _ _ hw, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [sq₂.lift_snd, Category.assoc, hb.comp_eq, ha.comp_eq]
  · refine IsCoCartesianEdge.of_isPullback sq₂ ?_
    rw [← component_comp, sq₂.lift_fst, component_comp]
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr sq _).2
      (Straightening.isCoCartesianEdge_of_vertical_invertible hR (Edge.mk' _) (hei x)
        (s := (q₀ ≫ ι₁).app _ x) ?_)
    rw [Edge.mk'_edge, ← component_comp, her, component_fst_comp]
  · refine sq₂.hom_ext ?_ ?_
    · rw [Category.assoc, sq₂.lift_fst, ← Category.assoc, he₀, Category.assoc, sq.lift_fst, hh₁,
        Category.assoc]
    · rw [Category.assoc, sq₂.lift_snd, ι₀_fst_assoc, Category.assoc, hb.comp_eq, ha.comp_eq]
  · refine sq₂.hom_ext ?_ ?_
    · rw [Category.assoc, sq₂.lift_fst, ← Category.assoc, he₁, Category.assoc, sq.lift_fst, hc₁]
    · rw [Category.assoc, sq₂.lift_snd, ι₁_fst_assoc, hc.comp_eq]

end InfinityCat
