import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CellLifting
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedCounit
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedSimplices
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedUnit

/-!
# Mixed maps with conditions at marked edges

Two sets of marked edges ask of mixed maps an invertible value at the first and a universal value
at the second. When a regular pairing attaches horns along which restriction of such mixed maps is
a trivial fibration, so is restriction to the subcomplex of the pairing.

## Main definitions

* `HigherFusion.markedClasses`: the components of mixed maps good at the marked edges.

## Main results

* `HigherFusion.markedClasses_eq`: it suffices to be good at the marked edges of a part.
* `HigherFusion.rlp_markedClasses`: the extension along a regular pairing.
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.Subcomplex (range homOfLE)

namespace HigherFusion

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁) {K K' : SSet.{0}}
  (L : K.Subcomplex) (M N : Set (K _⦋1⦌)) (g : K' ⟶ K)

/-- The components of mixed maps with invertible value at the edges over the first marked ones and
universal value at those over the second. -/
def markedClasses (P : K'.Subcomplex) :
    Set (SSet.π₀ (mixedMaps A.left (L.preimage g) P)) :=
  {c | (∀ (f : Δ[1] ⟶ K') (hf : range f ≤ P), SSet.yonedaEquiv (f ≫ g) ∈ M →
      c ∈ invertibleAt A.left (L.preimage g) f hf) ∧
    ∀ (f : Δ[1] ⟶ K') (hf : range f ≤ P)
      (hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f) ≤ L.preimage g ⊓ P),
      SSet.yonedaEquiv (f ≫ g) ∈ N → c ∈ universalAt A (L.preimage g) f hf hu}

variable {g}

theorem mapπ₀_mem_invertibleAt_iff {P Q : K'.Subcomplex} (h : P ≤ Q) (f : Δ[1] ⟶ K')
    (hf : range f ≤ P) (c : SSet.π₀ (mixedMaps A.left (L.preimage g) Q)) :
    SSet.mapπ₀ (mixedRestrict A.left (L.preimage g) h) c ∈
        invertibleAt A.left (L.preimage g) f hf ↔
      c ∈ invertibleAt A.left (L.preimage g) f (hf.trans h) := by
  rw [Set.mem_preimage, Set.mem_preimage, ← SSet.mapπ₀_comp_apply, mixedRestrict_snd_assoc,
    precomp_faceValue]

theorem mapπ₀_mem_universalAt_iff {P Q : K'.Subcomplex} (h : P ≤ Q) (f : Δ[1] ⟶ K')
    (hf : range f ≤ P)
    (hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f) ≤ L.preimage g ⊓ P)
    (c : SSet.π₀ (mixedMaps A.left (L.preimage g) Q)) :
    SSet.mapπ₀ (mixedRestrict A.left (L.preimage g) h) c ∈
        universalAt A (L.preimage g) f hf hu ↔
      c ∈ universalAt A (L.preimage g) f (hf.trans h) (hu.trans (inf_le_inf_left _ h)) := by
  rw [Set.mem_preimage, Set.mem_preimage, ← SSet.mapπ₀_comp_apply]
  exact iff_of_eq (congrArg (fun t ↦ SSet.mapπ₀ t c ∈ A.universalClasses)
    (mixedRestrict_mixedValue A.left (L.preimage g) f _ hf hu h))

theorem markedClasses_subset {P Q : K'.Subcomplex} (h : P ≤ Q) :
    markedClasses A L M N g Q ⊆
      SSet.mapπ₀ (mixedRestrict A.left (L.preimage g) h) ⁻¹' markedClasses A L M N g P :=
  fun c hc ↦ ⟨fun f hf hm ↦ (mapπ₀_mem_invertibleAt_iff A L h f hf c).2 (hc.1 f (hf.trans h) hm),
    fun f hf hu hm ↦ (mapπ₀_mem_universalAt_iff A L h f hf hu c).2
      (hc.2 f (hf.trans h) (hu.trans (inf_le_inf_left _ h)) hm)⟩

/-- When a part has all marked edges, good on it is good. -/
theorem markedClasses_eq {P Q : K'.Subcomplex} (h : P ≤ Q)
    (hP : ∀ f : Δ[1] ⟶ K', range f ≤ Q → SSet.yonedaEquiv (f ≫ g) ∈ M ∪ N → range f ≤ P) :
    markedClasses A L M N g Q =
      SSet.mapπ₀ (mixedRestrict A.left (L.preimage g) h) ⁻¹' markedClasses A L M N g P := by
  refine subset_antisymm (markedClasses_subset A L M N h) fun c hc ↦
    ⟨fun f hf hm ↦ (mapπ₀_mem_invertibleAt_iff A L h f _ c).1 (hc.1 f (hP f hf (Or.inl hm)) hm),
      fun f hf hu hm ↦ ?_⟩
  have hf' := hP f hf (Or.inr hm)
  exact (mapπ₀_mem_universalAt_iff A L h f hf' (le_inf (hu.trans inf_le_left)
    (by rintro _ _ ⟨y, rfl⟩; exact hf' _ ⟨_, rfl⟩)) c).1 (hc.2 f hf' _ hm)

variable (g) in
/-- Restriction of the marked mixed maps. -/
noncomputable abbrev markedRestrict {P Q : K'.Subcomplex} (h : P ≤ Q) :
    (componentsSubcomplex _ (markedClasses A L M N g Q) : SSet.{0}) ⟶
      (componentsSubcomplex _ (markedClasses A L M N g P) : SSet.{0}) :=
  componentsRestrict (mixedRestrict A.left (L.preimage g) h) (markedClasses_subset A L M N h)

section Simplices

variable {V : SSet.{0}}

/-- The value at an edge with source in the left part. -/
noncomputable def MixedSimplex.arrow (x : MixedSimplex A.left L V (op ⦋1⦌))
    (h : K.map (SimplexCategory.δ (1 : Fin 2)).op x.base ∈ L.obj _) : V ⟶ A.arrows :=
  pullback.lift (x.part _ h) x.main (x.part_comp _ h)

/-- An edge is good: its value is invertible over a first marked edge and universal over a second
one. -/
def MixedSimplex.IsGood (x : MixedSimplex A.left L V (op ⦋1⦌)) : Prop :=
  (x.base ∈ M → ∀ v, SSet.π₀.mk (x.main.app (op ⦋0⦌) v) ∈ C₁.invertibleClasses) ∧
    (x.base ∈ N → ∀ h v, SSet.π₀.mk ((x.arrow A L h).app (op ⦋0⦌) v) ∈ A.universalClasses)

theorem MixedSimplex.IsGood.map {W : SSet.{0}} (i : W ⟶ V)
    {x : MixedSimplex A.left L V (op ⦋1⦌)} (hx : x.IsGood A L M N) :
    MixedSimplex.IsGood A L M N ((mixedSimplicesMap i).app _ x) := by
  refine ⟨fun hm v ↦ hx.1 hm _, fun hm h v ↦ ?_⟩
  have e : MixedSimplex.arrow A L ((mixedSimplicesMap i).app _ x) h = i ≫ x.arrow A L h :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans ((congrArg (i ≫ ·)
      (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm))
      ((pullback.lift_snd _ _ _).trans ((congrArg (i ≫ ·)
        (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))
  rw [e]
  exact hx.2 hm h _

variable (V) in
/-- The mixed simplices all whose edges are good. -/
def goodSimplices : (mixedSimplices A.left L V).Subcomplex where
  obj n := {x | ∀ θ : n ⟶ op ⦋1⦌,
    MixedSimplex.IsGood A L M N ((mixedSimplices A.left L V).map θ x)}
  map θ x hx θ' := by
    have := hx (θ ≫ θ')
    rwa [Functor.map_comp_apply] at this

/-- Restriction of good simplices. -/
def goodSimplicesMap {W : SSet.{0}} (i : W ⟶ V) :
    (goodSimplices A L M N V : SSet.{0}) ⟶ (goodSimplices A L M N W : SSet.{0}) :=
  SSet.Subcomplex.lift ((goodSimplices A L M N V).ι ≫ mixedSimplicesMap i) (by
    rintro n _ ⟨x, rfl⟩ θ
    rw [← NatTrans.naturality_apply]
    exact MixedSimplex.IsGood.map A L M N i (x.2 θ))

variable {P : K'.Subcomplex} (ψ : V ⟶ mixedMaps A.left (L.preimage g) P)

theorem valueAt_eq_faceValue {X : SimplicialSpace.{0}} {B : K'.Subcomplex}
    (φ : V ⟶ mapSpace (discreteSpace (B : SSet.{0})) X) {n : ℕ} (f : Δ[n] ⟶ K')
    (hf : range f ≤ B) (x : (B : SSet.{0}) _⦋n⦌) (hx : x.1 = SSet.yonedaEquiv f) :
    valueAt φ x = φ ≫ faceValue X f hf := by
  refine congrArg (fun t ↦ φ ≫ mapSpace.precomp (discreteSpaceMap t) X ≫ _)
    ((cancel_mono B.ι).1 (Eq.trans ?_ (SSet.Subcomplex.lift_ι f hf).symm))
  exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg (B.ι.app _) (Equiv.apply_symm_apply _ x)).trans hx))

/-- A mixed map is marked when its mixed simplices are good. -/
theorem mem_markedClasses_iff :
    (∀ v, SSet.π₀.mk (ψ.app (op ⦋0⦌) v) ∈ markedClasses A L M N g P) ↔
      ∀ x : (P : SSet.{0}) _⦋1⦌, MixedSimplex.IsGood A L M N ((mixedSection ψ).app _ x) := by
  have hrange : ∀ {f : Δ[1] ⟶ K'}, range f ≤ P ↔ SSet.yonedaEquiv f ∈ P.obj _ := fun {f} ↦ by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
  have hy : ∀ (f : Δ[1] ⟶ K'), SSet.yonedaEquiv (f ≫ g) = g.app _ (SSet.yonedaEquiv f) :=
    fun f ↦ SSet.yonedaEquiv_comp f g
  have hsrc : ∀ (f : Δ[1] ⟶ K'),
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f) =
        K'.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv f) := fun f ↦
    SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (Eq.trans
      (congrArg (_ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply f).symm)
      (SSet.yonedaEquiv_symm_naturality_left _ _)))
  have hmain : ∀ (f : Δ[1] ⟶ K') (hf : range f ≤ P) (x : (P : SSet.{0}) _⦋1⦌),
      x.1 = SSet.yonedaEquiv f →
      ((mixedSection ψ).app _ x).main = (ψ ≫ pullback.snd _ _) ≫ faceValue C₁ f hf :=
    fun f hf x hx ↦ valueAt_eq_faceValue (ψ ≫ pullback.snd _ _) f hf x hx
  have harrow : ∀ (f : Δ[1] ⟶ K') (hf : range f ≤ P)
      (hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f) ≤ L.preimage g ⊓ P)
      (x : (P : SSet.{0}) _⦋1⦌) (h), x.1 = SSet.yonedaEquiv f →
      MixedSimplex.arrow A L ((mixedSection ψ).app _ x) h =
        ψ ≫ arrowValue A (L.preimage g) f hf hu := fun f hf hu x h hx ↦ by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (((valueAt_eq_faceValue (ψ ≫ pullback.fst _ _) _ hu _
        ((congrArg (K'.map _) hx).trans (hsrc f).symm)).trans (Category.assoc _ _ _)).trans ?_)
      exact ((congrArg (ψ ≫ ·) (mixedValue_fst _ _ _ _ _ _)).symm).trans (Category.assoc _ _ _).symm
    · refine (pullback.lift_snd _ _ _).trans (((hmain f hf x hx)).trans ?_)
      exact (Category.assoc _ _ _).trans
        (((congrArg (ψ ≫ ·) (mixedValue_snd _ _ _ _ _ _)).symm).trans (Category.assoc _ _ _).symm)
  constructor
  · intro hψ x
    have hx : x.1 = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x.1) :=
      (Equiv.apply_symm_apply _ _).symm
    have hf : range (SSet.yonedaEquiv.symm x.1) ≤ P := hrange.2 (hx ▸ x.2)
    have hb : ((mixedSection ψ).app _ x).base = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x.1 ≫ g) :=
      (congrArg (g.app _) hx).trans (hy _).symm
    refine ⟨fun hm v ↦ ?_, fun hm h v ↦ ?_⟩
    · have := (hψ v).1 _ hf (hb ▸ hm)
      rw [Set.mem_preimage, SSet.mapπ₀_mk] at this
      rw [hmain _ hf x hx]
      exact this
    · have hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          SSet.yonedaEquiv.symm x.1) ≤ L.preimage g ⊓ P := by
        rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff, hsrc, ← hx]
        exact map_mem_preimage_inf x _ h
      have := (hψ v).2 _ hf hu (hb ▸ hm)
      rw [Set.mem_preimage, SSet.mapπ₀_mk] at this
      rw [harrow _ hf hu x h hx]
      exact this
  · intro hψ v
    refine ⟨fun f hf hm ↦ ?_, fun f hf hu hm ↦ ?_⟩
    · rw [Set.mem_preimage, SSet.mapπ₀_mk]
      have hm' : g.app _ (SSet.yonedaEquiv f) ∈ M := hy f ▸ hm
      have := (hψ ⟨_, hrange.1 hf⟩).1 hm' v
      rw [hmain f hf ⟨_, hrange.1 hf⟩ rfl] at this
      exact this
    · rw [Set.mem_preimage, SSet.mapπ₀_mk]
      have h : K.map (SimplexCategory.δ (1 : Fin 2)).op (g.app _ (SSet.yonedaEquiv f)) ∈
          L.obj _ := by
        rw [← NatTrans.naturality_apply, ← hsrc]
        have hu' := (SSet.Subcomplex.ofSimplex_le_iff _ _).1
          ((SSet.Subcomplex.range_eq_ofSimplex _).ge.trans (hu.trans inf_le_left))
        exact hu'
      have hm' : g.app _ (SSet.yonedaEquiv f) ∈ N := hy f ▸ hm
      have := (hψ ⟨_, hrange.1 hf⟩).2 hm' h v
      rw [harrow f hf hu ⟨_, hrange.1 hf⟩ h rfl] at this
      exact this

/-- Marked mixed maps as sections in the good simplices. -/
theorem mixedSection_mem_goodSimplices (h : ∀ x : (P : SSet.{0}) _⦋1⦌,
      MixedSimplex.IsGood A L M N ((mixedSection ψ).app _ x)) :
    range (mixedSection ψ) ≤ goodSimplices A L M N V := by
  rintro n _ ⟨x, rfl⟩ θ
  rw [← NatTrans.naturality_apply]
  exact h _

end Simplices

/-- **Extension along a regular pairing.** Restriction of marked mixed maps to a subcomplex is a
trivial fibration when it is one on the horns of a regular pairing. -/
theorem rlp_markedClasses {K₀ : K.Subcomplex} (r : K₀.PairingCore) [r.IsRegular]
    (h : ∀ t, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (markedRestrict A L M N (SSet.yonedaEquiv.symm (r.simplex t))
        (le_top : SSet.horn (r.dim t + 1) (r.index t) ≤ ⊤))) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (markedRestrict A L M N (𝟙 K) (le_top : K₀ ≤ ⊤)) := by
  intro U V i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let good := goodSimplices A L M N
  let aψ := a ≫ (componentsSubcomplex _ (markedClasses A L M N (𝟙 K) ⊤)).ι
  let bψ := b ≫ (componentsSubcomplex _ (markedClasses A L M N (𝟙 K) K₀)).ι
  have hab : i ≫ bψ = aψ ≫ mixedRestrict A.left (L.preimage (𝟙 K)) le_top := by
    rw [← sq.w_assoc, componentsRestrict_ι, Category.assoc]
  have haψ : range (mixedSection aψ) ≤ good U := mixedSection_mem_goodSimplices A L M N _
    ((mem_markedClasses_iff A L M N aψ).1 fun v ↦ π₀_mk_mem_of_componentsSubcomplex _ (a.app _ v))
  have hbψ : range (mixedSection bψ) ≤ good V := mixedSection_mem_goodSimplices A L M N _
    ((mem_markedClasses_iff A L M N bψ).1 fun v ↦ π₀_mk_mem_of_componentsSubcomplex _ (b.app _ v))
  let sa : K ⟶ (good U : SSet.{0}) :=
    (SSet.Subcomplex.topIso K).inv ≫ SSet.Subcomplex.lift _ haψ
  let sb : (K₀ : SSet.{0}) ⟶ (good V : SSet.{0}) := SSet.Subcomplex.lift _ hbψ
  let p := goodSimplicesMap A L M N i
  have w : sb ≫ p = K₀.ι ≫ sa := by
    refine (cancel_mono (good U).ι).1 ?_
    simp only [Category.assoc, p, sa, sb, good, goodSimplicesMap, SSet.Subcomplex.lift_ι]
    exact (mixedSection_comp i bψ).symm.trans
      ((congrArg mixedSection hab).trans (mixedSection_restrict aψ le_top))
  have horn : ∀ t (c : ((SSet.horn (r.dim t + 1) (r.index t) : SSet.Subcomplex Δ[_]) : SSet.{0}) ⟶
      (good V : SSet.{0})),
      c ≫ p = (SSet.horn (r.dim t + 1) (r.index t)).ι ≫ SSet.yonedaEquiv.symm (r.simplex t) ≫ sa →
      ∃ l, (SSet.horn (r.dim t + 1) (r.index t)).ι ≫ l = c ∧
        l ≫ p = SSet.yonedaEquiv.symm (r.simplex t) ≫ sa := by
    intro t c hc
    let g : Δ[r.dim t + 1] ⟶ K := SSet.yonedaEquiv.symm (r.simplex t)
    let Λ : (Δ[r.dim t + 1] : SSet.{0}).Subcomplex := SSet.horn (r.dim t + 1) (r.index t)
    have hp : p ≫ (good U).ι = (good V).ι ≫ mixedSimplicesMap i := SSet.Subcomplex.lift_ι _ _
    have hsa : sa ≫ (good U).ι ≫ mixedBase A.left L U = 𝟙 K :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ haψ)))).trans
          ((congrArg (_ ≫ ·) ((mixedSection_base _).trans (Category.comp_id _))).trans
            (SSet.Subcomplex.topIso K).inv_hom_id))
    have hcb : (c ≫ (good V).ι) ≫ mixedBase A.left L V = Λ.ι ≫ g := by
      have h' := congrArg (fun e ↦ e ≫ (good U).ι ≫ mixedBase A.left L U) hc
      simp only [Category.assoc] at h'
      rw [reassoc_of% hp, mixedSimplicesMap_base, hsa, Category.comp_id] at h'
      exact (Category.assoc _ _ _).trans h'
    have htb : ((⊤ : (Δ[r.dim t + 1] : SSet.{0}).Subcomplex).ι ≫ g ≫ sa ≫ (good U).ι) ≫
        mixedBase A.left L U = (⊤ : (Δ[r.dim t + 1] : SSet.{0}).Subcomplex).ι ≫ g := by
      simp only [Category.assoc]
      rw [hsa, Category.comp_id]
    obtain ⟨ψc, hψc⟩ := exists_mixedSection _ hcb
    obtain ⟨ψt, hψt⟩ := exists_mixedSection _ htb
    have hc' : ∀ v, SSet.π₀.mk (ψc.app _ v) ∈ markedClasses A L M N g Λ :=
      (mem_markedClasses_iff A L M N ψc).2 fun x ↦ by
        rw [hψc]
        have := (c.app _ x).2 (𝟙 _)
        rwa [Functor.map_id_apply] at this
    have ht' : ∀ v, SSet.π₀.mk (ψt.app _ v) ∈ markedClasses A L M N g ⊤ :=
      (mem_markedClasses_iff A L M N ψt).2 fun x ↦ by
        rw [hψt]
        have := (sa.app _ (g.app _ x.1)).2 (𝟙 _)
        rwa [Functor.map_id_apply] at this
    have hcomp : i ≫ ψc = ψt ≫ mixedRestrict A.left (L.preimage g) le_top := by
      refine mixedSection_injective ((mixedSection_comp i ψc).trans (Eq.trans ?_
        (mixedSection_restrict ψt le_top).symm))
      rw [hψc, hψt, Category.assoc, ← hp, reassoc_of% hc]
      exact (SSet.Subcomplex.homOfLE_ι_assoc _ _).symm
    have sq' : CommSq (componentsLift _ ψt ht') i
        (markedRestrict A L M N g (le_top : Λ ≤ ⊤)) (componentsLift _ ψc hc') :=
      ⟨(cancel_mono (componentsSubcomplex _ (markedClasses A L M N g Λ)).ι).1 (by
        simp only [Category.assoc, componentsRestrict_ι, componentsLift_ι, componentsLift_ι_assoc]
        exact hcomp.symm)⟩
    have := h t i hi
    let ψ := sq'.lift ≫ (componentsSubcomplex _ (markedClasses A L M N g ⊤)).ι
    have hψ : range (mixedSection ψ) ≤ good V := mixedSection_mem_goodSimplices A L M N _
      ((mem_markedClasses_iff A L M N ψ).1 fun v ↦
        π₀_mk_mem_of_componentsSubcomplex _ (sq'.lift.app _ v))
    refine ⟨(SSet.Subcomplex.topIso _).inv ≫ SSet.Subcomplex.lift _ hψ,
      (cancel_mono (good V).ι).1 ?_, (cancel_mono (good U).ι).1 ?_⟩
    · have e : mixedSection ψc = SSet.Subcomplex.homOfLE le_top ≫ mixedSection ψ := by
        rw [← mixedSection_restrict]
        refine congrArg mixedSection ?_
        refine (componentsLift_ι _ ψc hc').symm.trans
          ((congrArg (· ≫ (componentsSubcomplex _ _).ι) sq'.fac_right).symm.trans ?_)
        simp only [ψ, Category.assoc, componentsRestrict_ι]
      rw [hψc] at e
      simp only [Category.assoc, SSet.Subcomplex.lift_ι]
      exact e.symm
    · simp only [Category.assoc, hp, SSet.Subcomplex.lift_ι_assoc]
      rw [← mixedSection_comp, show i ≫ ψ = ψt by
        simp [ψ, ← Category.assoc, sq'.fac_left], hψt]
      exact (SSet.Subcomplex.topIso _).inv_hom_id_assoc _
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_pairing r p sb sa w horn
  have hl'' : l ≫ (good V).ι ≫ mixedSimplicesMap i =
      (SSet.Subcomplex.topIso K).inv ≫ mixedSection aψ :=
    (congrArg (l ≫ ·) (SSet.Subcomplex.lift_ι _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (good U).ι) hl').trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ haψ)))))
  have hbase : ((SSet.Subcomplex.topIso K).hom ≫ l ≫ (good V).ι) ≫ mixedBase A.left L V =
      (⊤ : K.Subcomplex).ι ≫ 𝟙 K := by
    have := congrArg (fun t ↦ (SSet.Subcomplex.topIso K).hom ≫ t ≫ mixedBase A.left L U) hl''
    simpa [Category.assoc] using this
  obtain ⟨ψ, hψ⟩ := exists_mixedSection _ hbase
  have hmem : ∀ v, SSet.π₀.mk (ψ.app _ v) ∈ markedClasses A L M N (𝟙 K) ⊤ :=
    (mem_markedClasses_iff A L M N ψ).2 fun x ↦ by
      rw [hψ]
      have := (l.app _ ((SSet.Subcomplex.topIso K).hom.app _ x)).2 (𝟙 _)
      rwa [Functor.map_id_apply] at this
  refine CommSq.HasLift.mk' ⟨componentsLift _ ψ hmem, ?_, ?_⟩
  · refine (cancel_mono (componentsSubcomplex _ _).ι).1 ((Category.assoc _ _ _).trans ?_)
    rw [componentsLift_ι]
    refine mixedSection_injective ?_
    rw [mixedSection_comp, hψ]
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (congrArg (_ ≫ ·) hl'')).trans ((SSet.Subcomplex.topIso K).hom_inv_id_assoc _)
  · refine (cancel_mono (componentsSubcomplex _ _).ι).1 ((Category.assoc _ _ _).trans ?_)
    rw [componentsRestrict_ι, componentsLift_ι_assoc]
    refine mixedSection_injective ?_
    rw [mixedSection_restrict, hψ]
    have := congrArg (· ≫ (good V).ι) hl
    simp only [Category.assoc, sb, SSet.Subcomplex.lift_ι] at this
    exact this

end HigherFusion
