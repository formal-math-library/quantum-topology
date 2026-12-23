import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.FullSubcomplex

/-!
# Descent to a full simplicial subset, locally at its vertices

Let `f : U ⟶ K` be a left fibration with labelled source and `P` a set of vertices.  If sections
descend to the image of `f`, there are initial tuples over `P` for all labellings, and the same
holds in the slices under the vertices in `P`, then sections descend to the full simplicial subset
on `P`.

## Main results

* `InfinityCat.isIso_sliceToFull`: slices of full simplicial subsets.
* `DerivedGeometry.descends_fullSubcomplex_of_forall_slice`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase)

namespace InfinityCat

variable {K : SSet.{u}} (P : Set (K _⦋0⦌)) (z : (fullSubcomplex K P : SSet.{u}) _⦋0⦌)

/-- The slice of a full simplicial subset under a vertex goes to the part over it of the slice. -/
noncomputable def sliceToFull :
    altSlice (const z : Δ[0] ⟶ (fullSubcomplex K P : SSet.{u})) ⟶
      (fullSubcomplex (altSlice (const z.1 : Δ[0] ⟶ K))
        ((altSlice.forget (const z.1 : Δ[0] ⟶ K)).app _ ⁻¹' P) : SSet.{u}) :=
  Subcomplex.lift (altSlice.postcomp (fullSubcomplex K P).ι rfl) (range_le_fullSubcomplex _
    fun s => (congrArg (· ∈ P) (SSet.yonedaEquiv_comp s.1.2 (fullSubcomplex K P).ι)).mpr
      ((vertex_mem_fullSubcomplex_iff (P := P) _).1
        ((altSlice.forget (const z : Δ[0] ⟶ (fullSubcomplex K P : SSet.{u}))).app _ s).2))

/-- **The slice of a full simplicial subset under a vertex is full in the slice.** -/
theorem isIso_sliceToFull : IsIso (sliceToFull P z) := by
  have : ∀ n, IsIso ((sliceToFull P z).app n) := fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · intro s t h
    have h' := congrArg (fun w => w.1.1) h
    exact altSlice.obj_ext ((cancel_mono (fullSubcomplex K P).ι).1 (congrArg Prod.fst h'))
      ((cancel_mono (fullSubcomplex K P).ι).1 (congrArg Prod.snd h'))
  rintro ⟨⟨⟨G, v⟩, h₀, h₁⟩, hs⟩
  dsimp at h₀ h₁
  have hv : ∀ y, v.app (op ⦋0⦌) y ∈ P := fun y => by
    obtain ⟨i, rfl⟩ : ∃ i : ⦋0⦌ ⟶ n.unop,
        (stdSimplex.obj n.unop : SSet.{u}).map i.op (stdSimplex.objEquiv.symm (𝟙 _)) = y :=
      ⟨stdSimplex.objEquiv y, (stdSimplex.objEquiv).injective (by
        rw [stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]; simp)⟩
    exact (congrArg (· ∈ P) ((NatTrans.naturality_apply
      (altSlice.forget (const z.1 : Δ[0] ⟶ K)) i.op _).trans
        (NatTrans.naturality_apply v i.op _).symm)).mp (hs i)
  have hG : ∀ y, G.app (op ⦋0⦌) y ∈ P := fun y => by
    obtain ⟨a, e⟩ := y
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases j
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) a
      refine (congrArg (· ∈ P) (h.trans ?_)).mpr ((vertex_mem_fullSubcomplex_iff _).1 z.2)
      exact (congrArg (fun θ => K.map θ z.1)
        (congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 _)))).trans (K.map_id_apply _ z.1)
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) a
      exact (congrArg (· ∈ P) h).mpr (hv a.2)
  let G' : (Δ[0] ⊗ stdSimplex.obj n.unop) ⊗ Δ[1] ⟶ (fullSubcomplex K P : SSet.{u}) :=
    Subcomplex.lift G (range_le_fullSubcomplex _ hG)
  let v' : stdSimplex.obj n.unop ⟶ (fullSubcomplex K P : SSet.{u}) :=
    Subcomplex.lift v (range_le_fullSubcomplex _ hv)
  refine ⟨⟨(G', v'), ?_, ?_⟩,
    Subtype.ext (altSlice.obj_ext (Subcomplex.lift_ι G (range_le_fullSubcomplex _ hG))
      (Subcomplex.lift_ι v (range_le_fullSubcomplex _ hv)))⟩
  · rw [← cancel_mono (fullSubcomplex K P).ι, Category.assoc, Subcomplex.lift_ι, h₀]
    rfl
  · rw [← cancel_mono (fullSubcomplex K P).ι, Category.assoc, Subcomplex.lift_ι, h₁,
      Category.assoc, Subcomplex.lift_ι]

/-- The comparison of slices lies over the inclusion of the full simplicial subset. -/
theorem sliceToFull_forget :
    sliceToFull P z ≫ (fullSubcomplex (altSlice (const z.1 : Δ[0] ⟶ K))
        ((altSlice.forget (const z.1 : Δ[0] ⟶ K)).app _ ⁻¹' P)).ι ≫ altSlice.forget _ =
      altSlice.forget _ ≫ (fullSubcomplex K P).ι := by
  ext n s
  exact SSet.yonedaEquiv_comp _ _

end InfinityCat

namespace DerivedGeometry

variable {U K X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S] [Quasicategory K]
  {I : Type u} [SmallCategory I] {e : I ⥤ SimplexCategory} {D : I ⥤ I} {η : 𝟭 I ⟶ D}
  {i₀ : I} {η₀ : (Functor.const I).obj i₀ ⟶ D} {τ : D ⋙ e ⟶ e ⋙ shiftSimplex}
  {Λ : Type u} {c : ∀ n, U.obj n → Λ}
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)

/-- **Descent to a full simplicial subset from descent at its vertices.** -/
theorem descends_fullSubcomplex_of_forall_slice (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    {f : U ⟶ K} (hf : leftFibrations f) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0)
    (P : Set (K _⦋0⦌)) (x : ∀ j, ((labelledTuples e f c hc).obj (op j)) _⦋0⦌)
    (hx : ∀ j, IsStronglyInitial (x j)) (hP : ∀ j, (x j).1.1.1 ∈ P)
    (hW : Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι)
    (hlocal : ∀ z ∈ P, Descends q (altSlice.forget (const z : Δ[0] ⟶ K) ≫ v)
      (InfinityCat.fullSubcomplex (altSlice (const z : Δ[0] ⟶ K))
        (imageVertices (toBase f (altSlice.forget (const z : Δ[0] ⟶ K))))).ι)
    (htuples : ∀ z ∈ P, ∀ j, ∃ t : ((labelledTuples e
        (toBase f (altSlice.forget (const z : Δ[0] ⟶ K)))
        (familyLabel c f (altSlice.forget (const z : Δ[0] ⟶ K))) (fun φ w => hc φ w.1.1)).obj
          (op j)) _⦋0⦌,
      IsStronglyInitial t ∧ (altSlice.forget (const z : Δ[0] ⟶ K)).app _ t.1.1.1 ∈ P) :
    Descends q v (InfinityCat.fullSubcomplex K P).ι := by
  refine (descends_fullSubcomplex_iff (D := D) (η := η) (η₀ := η₀) (τ := τ) hc hq v hf hi₀ hη hη₀ P
    x hx hP hW).2 ?_
  refine MarkedPair.descends_of_forall_slice hq _ fun z =>
    (MarkedPair.descends_toBase_ι_iff hq.1 _ _ _).2 ?_
  have hz : z.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 z.2
  let g := altSlice.forget (const z.1 : Δ[0] ⟶ K)
  let Q := InfinityCat.fullSubcomplex (altSlice (const z.1 : Δ[0] ⟶ K)) (g.app _ ⁻¹' P)
  choose t ht htP using htuples z.1 hz
  have hfg : leftFibrations (toBase f g) := leftFibrations_toBase hf g
  have hQ : Descends q (g ≫ v) Q.ι := by
    let c := altSlice.coconeVertexOf (p := (const z.1 : Δ[0] ⟶ K)) (const z.1) z.1
      (comp_const _ _) (comp_const _ _)
    have hc : c ∈ Q.obj (op ⦋0⦌) := (vertex_mem_fullSubcomplex_iff _).2
      ((congrArg (· ∈ P) (SSet.yonedaEquiv_const z.1)).mpr hz)
    have hci : IsStronglyInitial c := HomInitial.isStronglyInitial_identity z.1
    let c' : (Q : SSet.{u}) _⦋0⦌ := ⟨c, hc⟩
    have hci' : IsStronglyInitial c' :=
      isStronglyInitial_of_mono Q.ι (fun n w hw => ⟨⟨w, fun i => by
        obtain ⟨a, ha⟩ := hw i
        exact ha ▸ (vertex_mem_fullSubcomplex_iff _).1 a.2⟩, rfl⟩) hci
    have : Mono (SSet.yonedaEquiv.symm c') :=
      SSet.stdSimplex.isTerminalObj₀.mono_from _
    have h₁ := MarkedPair.descends_of_leftAnodyne hq hci'.leftAnodyne (Q.ι ≫ g ≫ v)
    have : Mono (SSet.yonedaEquiv.symm c) := SSet.stdSimplex.isTerminalObj₀.mono_from _
    have h₂ := MarkedPair.descends_of_leftAnodyne hq hci.leftAnodyne (g ≫ v)
    have he : SSet.yonedaEquiv.symm c' ≫ Q.ι =
        SSet.yonedaEquiv.symm c := SSet.yonedaEquiv_symm_comp _ _
    rw [← he] at h₂
    exact MarkedPair.Descends.of_comp_right h₁ h₂
  have h := (descends_fullSubcomplex_iff (D := D) (η := η) (η₀ := η₀) (τ := τ)
    (c := familyLabel c f g) (fun φ w => hc φ w.1.1) hq (g ≫ v) hfg hi₀
    hη hη₀ (g.app _ ⁻¹' P) t ht htP (hlocal z.1 hz)).1 hQ
  have := isIso_sliceToFull P z
  have h' := MarkedPair.descends_preimage_ι_of_isIso hq.1 (sliceToFull P z) _ h
  have hcomp := sliceToFull_forget P z
  have hv : sliceToFull P z ≫ Q.ι ≫ g ≫ v =
      altSlice.forget _ ≫ (InfinityCat.fullSubcomplex K P).ι ≫ v := by
    rw [← Category.assoc Q.ι g, ← Category.assoc (sliceToFull P z), hcomp, Category.assoc]
  have hW' : (((InfinityCat.fullSubcomplex (altSlice (const z.1 : Δ[0] ⟶ K))
      (imageVertices (toBase f g))).preimage Q.ι).preimage (sliceToFull P z)) =
      ((InfinityCat.fullSubcomplex K (imageVertices f)).preimage
        (InfinityCat.fullSubcomplex K P).ι).preimage (altSlice.forget _) := by
    rw [fullSubcomplex_imageVertices_toBase]
    refine Subfunctor.ext (funext fun n => Set.ext fun s => ?_)
    exact (congrArg (· ∈ (InfinityCat.fullSubcomplex K (imageVertices f)).obj n)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp n) s)).to_iff
  rw [hv, hW'] at h'
  exact h'

end DerivedGeometry
