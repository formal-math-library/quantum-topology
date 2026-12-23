/-
Families over two copies of a pointed finite set are pairs of families.
-/
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.Projections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Pushforward

/-!
# Pairings in a symmetric monoidal infinity-category

For a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` the objects over doubled pointed
sets are, by the pushforwards along the two projections and the Segal condition, equivalent over
`N(Fin_*)` to pairs of objects over the same pointed set.  So any two maps to `V` over one map to
`N(Fin_*)` are the projections of a map over its double, unique up to natural equivalence over
the base, which keeps the coCartesian edges that both keep.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalence_toMembers`: the equivalence.
* `FieldTheoryResults.DefectTriple.exists_isPairing`, `FieldTheoryResults.DefectTriple.IsPairing.unique`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {K L V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : K ⟶ NFin.{u}}

/-- The map `d` over the double of `b` projects to `a` and `a'`. -/
def IsPairing (q : V ⟶ NFin.{u}) (b : K ⟶ NFin.{u}) (d a a' : K ⟶ V) : Prop :=
  IsPushforward q b (copyProj 0) d a ∧ IsPushforward q b (copyProj 1) d a'

section Segal

variable (q)

/-- The objects over doubled pointed sets. -/
abbrev doubledObjects : SSet.{u} :=
  pullback q (indexMap FinPtd.double.{u})

/-- The pointed set of an object over its double. -/
abbrev doubledProj : doubledObjects q ⟶ NFin.{u} :=
  pullback.snd q (indexMap FinPtd.double.{u})

/-- Pairs of objects over one pointed set. -/
abbrev memberPairs : SSet.{u} :=
  pullback (q ⊗ₘ q) (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (𝟙 NFin.{u}))

/-- The pointed set of a pair. -/
def memberPairs.proj : memberPairs q ⟶ NFin.{u} :=
  pullback.snd _ _

/-- The first member of a pair. -/
def memberPairs.left : memberPairs q ⟶ V :=
  pullback.fst _ _ ≫ fst _ _

/-- The second member of a pair. -/
def memberPairs.right : memberPairs q ⟶ V :=
  pullback.fst _ _ ≫ snd _ _

/-- The first member lies over the pointed set. -/
@[reassoc]
theorem memberPairs.left_comp : memberPairs.left q ≫ q = memberPairs.proj q := by
  have h := (pullback.condition (f := q ⊗ₘ q)
    (g := CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (𝟙 NFin.{u}))) =≫ fst _ _
  simpa [memberPairs.left, memberPairs.proj] using h

/-- The second member lies over the pointed set. -/
@[reassoc]
theorem memberPairs.right_comp : memberPairs.right q ≫ q = memberPairs.proj q := by
  have h := (pullback.condition (f := q ⊗ₘ q)
    (g := CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (𝟙 NFin.{u}))) =≫ snd _ _
  simpa [memberPairs.right, memberPairs.proj] using h

variable {q}

/-- Maps to pairs are determined by their members. -/
theorem memberPairs.hom_ext {f g : K ⟶ memberPairs q}
    (h₀ : f ≫ memberPairs.left q = g ≫ memberPairs.left q)
    (h₁ : f ≫ memberPairs.right q = g ≫ memberPairs.right q) : f = g := by
  refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simpa [memberPairs.left] using h₀
  · simpa [memberPairs.right] using h₁
  · have := congrArg (· ≫ q) h₀
    simpa [memberPairs.left_comp, memberPairs.proj] using this

/-- Two maps over one map to pointed sets form a map to pairs. -/
theorem memberPairs.exists_pair {a a' : K ⟶ V} (ha : a ≫ q = b) (ha' : a' ≫ q = b) :
    ∃ c : K ⟶ memberPairs q, c ≫ memberPairs.left q = a ∧ c ≫ memberPairs.right q = a' ∧
      c ≫ memberPairs.proj q = b := by
  refine ⟨pullback.lift (CartesianMonoidalCategory.lift a a') b ?_, ?_, ?_,
    pullback.lift_snd _ _ _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [ha, ha']
  · rw [memberPairs.left, pullback.lift_fst_assoc, lift_fst]
  · rw [memberPairs.right, pullback.lift_fst_assoc, lift_snd]

variable (hq : IsSymmetricMonoidal q)

include hq

/-- The objects over doubled pointed sets form a coCartesian fibration. -/
theorem isCoCartesianFibration_doubledProj : IsCoCartesianFibration (doubledProj q) :=
  hq.isCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)

/-- Pairs form a coCartesian fibration. -/
theorem isCoCartesianFibration_memberPairs : IsCoCartesianFibration (memberPairs.proj q) :=
  (hq.isCoCartesianFibration.tensorHom hq.isCoCartesianFibration).of_isPullback
    (IsPullback.of_hasPullback _ _)

omit hq in
/-- A pair of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge_memberPairs {e : (memberPairs q) _⦋1⦌}
    (h₀ : IsCoCartesianEdge q ((memberPairs.left q).app _ e))
    (h₁ : IsCoCartesianEdge q ((memberPairs.right q).app _ e)) :
    IsCoCartesianEdge (memberPairs.proj q) e :=
  IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
    (IsCoCartesianEdge.tensorHom h₀ h₁)

/-- The image of a coCartesian edge of objects over doubled sets is coCartesian. -/
theorem isCoCartesianEdge_doubled_fst {e : (doubledObjects q) _⦋1⦌}
    (he : IsCoCartesianEdge (doubledProj q) e) :
    IsCoCartesianEdge q ((pullback.fst q (indexMap FinPtd.double.{u})).app _ e) :=
  hq.isCoCartesianFibration.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he

omit hq in
/-- On one pointed set the homotopy of a natural transformation is its component. -/
theorem const_comp_indexHomotopy {F G : FinPtd.{u} ⥤ FinPtd.{u}} (ν : F ⟶ G) (n : FinPtd.{u}) :
    (SSet.const (nerveEquiv.symm n) : K ⟶ NFin.{u}) ▷ Δ[1] ≫ indexHomotopy ν =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (ν.app n)).edge := by
  have h : lift (SSet.const (nerveEquiv.symm n)) (𝟙 Δ[1]) ≫ indexHomotopy ν =
      SSet.yonedaEquiv.symm (nerve.edgeMk (ν.app n)).edge :=
    SSet.yonedaEquiv.injective ((component_nerveHomotopy ν n).trans
      (Equiv.apply_symm_apply _ _).symm)
  rw [← h]
  rfl

omit hq in
/-- The pushforward along a projection is, on the fibre at one pointed set, an associated
functor. -/
theorem exists_associated_of_isPushforward {k : Fin 2} {R : doubledObjects q ⟶ V}
    (hR : IsPushforward q (doubledProj q) (copyProj k) (pullback.fst _ _) R) (n : ℕ)
    (e : (fibre (doubledProj q) (NFin.pt n) : SSet.{u}) ≅ fibre q (NFin.pt.{u} (2 * n)))
    (he : e.hom ≫ (fibre q (NFin.pt.{u} (2 * n))).ι =
      (fibre (doubledProj q) (NFin.pt n)).ι ≫ pullback.fst _ _) :
    ∃ G : (fibre q (NFin.pt.{u} (2 * n)) : SSet.{u}) ⟶ fibre q (NFin.pt n),
      IsAssociatedFunctor q (nerve.edgeMk ((copyProj.{u} k).app (FinPtd.of n))) G ∧
      e.hom ≫ G ≫ (fibre q (NFin.pt n)).ι = (fibre (doubledProj q) (NFin.pt n)).ι ≫ R := by
  have hRq : R ≫ q = doubledProj q := hR.comp_target
  obtain ⟨h, h₀, h₁, hh, hc⟩ := hR
  let a : (fibre q (NFin.pt.{u} (2 * n)) : SSet.{u}) ⟶ doubledObjects q :=
    e.inv ≫ (fibre (doubledProj q) (NFin.pt n)).ι
  have ha : a ≫ doubledProj q = SSet.const (NFin.pt n) := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  let G : (fibre q (NFin.pt.{u} (2 * n)) : SSet.{u}) ⟶ fibre q (NFin.pt n) :=
    Subcomplex.lift (a ≫ R) (range_le_fibre q _ _ (by rw [Category.assoc, hRq, ha]))
  have H₁ : (a ▷ Δ[1] ≫ h) ≫ q = snd _ Δ[1] ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk ((copyProj.{u} k).app (FinPtd.of n))).edge := by
    rw [Category.assoc, hh, ← comp_whiskerRight_assoc, ha]
    exact const_comp_indexHomotopy (copyProj k) (FinPtd.of n)
  have H₂ : ∀ z, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ a ▷ Δ[1] ≫ h)) := fun z => by
    rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  have H₃ : ι₀ ≫ a ▷ Δ[1] ≫ h = (fibre q (NFin.pt.{u} (2 * n))).ι := by
    rw [ι₀_comp_assoc, h₀, Category.assoc, ← he, Iso.inv_hom_id_assoc]
  have H₄ : ι₁ ≫ a ▷ Δ[1] ≫ h = G ≫ (fibre q (NFin.pt n)).ι := by
    rw [ι₁_comp_assoc, h₁, Subcomplex.lift_ι]
  refine ⟨G, ⟨a ▷ Δ[1] ≫ h, ⟨H₁, H₂⟩, H₃, H₄⟩, ?_⟩
  rw [Subcomplex.lift_ι, ← Category.assoc e.hom, Iso.hom_inv_id_assoc]

variable {R : Fin 2 → (doubledObjects q ⟶ V)}
  (hR : ∀ k, IsPushforward q (doubledProj q) (copyProj k) (pullback.fst _ _) (R k))
  {Φ : doubledObjects q ⟶ memberPairs q} (hΦ₀ : Φ ≫ memberPairs.left q = R 0)
  (hΦ₁ : Φ ≫ memberPairs.right q = R 1)

omit hq in
include hR hΦ₀ in
/-- The map to pairs lies over pointed sets. -/
theorem toMembers_proj : Φ ≫ memberPairs.proj q = doubledProj q := by
  rw [← memberPairs.left_comp, reassoc_of% hΦ₀]
  exact (hR 0).comp_target

include hR hΦ₀ hΦ₁

/-- The map to pairs keeps coCartesian edges. -/
theorem isCoCartesianEdge_toMembers {e : (doubledObjects q) _⦋1⦌}
    (he : IsCoCartesianEdge (doubledProj q) e) :
    IsCoCartesianEdge (memberPairs.proj q) (Φ.app _ e) := by
  refine isCoCartesianEdge_memberPairs ?_ ?_
  · rw [← NatTrans.comp_app_apply, hΦ₀]
    exact (hR 0).isCoCartesianEdge_app hq.isCoCartesianFibration
      (isCoCartesianEdge_doubled_fst hq he)
  · rw [← NatTrans.comp_app_apply, hΦ₁]
    exact (hR 1).isCoCartesianEdge_app hq.isCoCartesianFibration
      (isCoCartesianEdge_doubled_fst hq he)

/-- **Objects over doubled pointed sets are pairs.** -/
theorem isEquivalence_toMembers : IsEquivalence Φ := by
  have hsrc := isCoCartesianFibration_doubledProj hq
  have htgt := isCoCartesianFibration_memberPairs hq
  suffices h : ∀ (r : doubledObjects q ⟶ NFin.{u}) (hr : Φ ≫ memberPairs.proj q = r),
      IsCoCartesianFibration r → (∀ e, IsCoCartesianEdge r e →
        IsCoCartesianEdge (memberPairs.proj q) (Φ.app _ e)) →
      (∀ n, IsEquivalence (fibreMap Φ hr n)) → IsEquivalence Φ by
    refine h _ (toMembers_proj hR hΦ₀) hsrc
      (fun e he => isCoCartesianEdge_toMembers hq hR hΦ₀ hΦ₁ he) fun v => ?_
    obtain ⟨n, rfl⟩ : ∃ n, NFin.pt.{u} n = v :=
      ⟨(ComposableArrows.left (v : ComposableArrows FinPtd.{u} 0)).card, ComposableArrows.ext₀ rfl⟩
    obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
      (IsPullback.of_hasPullback q (indexMap FinPtd.double.{u})) (s := NFin.pt n)
      (v := NFin.pt.{u} (2 * n)) (ComposableArrows.ext₀ rfl)
    choose G hG hGR using fun k => exists_associated_of_isPushforward (hR k) n e he
    have hpart : IsEquivalence (Limits.Pi.lift fun c : ULift.{u} (Fin 2) => G c.down) :=
      isEquivalence_pi_lift_of_partition (p := q) (k := fun _ : ULift.{u} (Fin 2) => n)
        (α := fun c => (copyProj.{u} c.down).app (FinPtd.of n))
        (fun c => isInert_copyProj c.down (FinPtd.of n))
        (fun x => by
          obtain ⟨k, hk, hku⟩ := existsUnique_copyProj_ne_none (FinPtd.of.{u} n) x
          exact ⟨⟨k⟩, hk, fun c hc => ULift.ext _ _ (hku c.down hc)⟩)
        fun c => hG c.down
    -- pairs in the fibre are pairs of objects
    let U : SSet.{u} := (fibre q (NFin.pt n) : SSet.{u})
    let split : (∏ᶜ fun _ : ULift.{u} (Fin 2) => U) ⟶ U ⊗ U :=
      CartesianMonoidalCategory.lift (Pi.π _ ⟨0⟩) (Pi.π _ ⟨1⟩)
    let merge : U ⊗ U ⟶ ∏ᶜ fun _ : ULift.{u} (Fin 2) => U :=
      Limits.Pi.lift fun c => ![fst U U, snd U U] c.down
    have : IsIso split := by
      refine ⟨merge, Pi.hom_ext _ _ fun ⟨i⟩ => ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
      · fin_cases i <;> simp [split, merge]
      · simp [split, merge]
      · simp [split, merge]
    let members : (fibre (memberPairs.proj q) (NFin.pt n) : SSet.{u}) ⟶ U ⊗ U :=
      CartesianMonoidalCategory.lift
        (fibreMap (memberPairs.left q) (memberPairs.left_comp q) (NFin.pt n))
        (fibreMap (memberPairs.right q) (memberPairs.right_comp q) (NFin.pt n))
    obtain ⟨c, hc₀, hc₁, hcp⟩ := memberPairs.exists_pair (q := q)
      (b := SSet.const (NFin.pt n)) (a := fst U U ≫ (fibre q (NFin.pt n)).ι)
      (a' := snd U U ≫ (fibre q (NFin.pt n)).ι)
      (by rw [Category.assoc, fibre_ι_comp, comp_const])
      (by rw [Category.assoc, fibre_ι_comp, comp_const])
    have : IsIso members := by
      refine ⟨Subcomplex.lift c (range_le_fibre _ _ _ hcp), ?_, ?_⟩
      · rw [← cancel_mono (fibre (memberPairs.proj q) (NFin.pt n)).ι, Category.assoc,
          Subcomplex.lift_ι, Category.id_comp]
        refine memberPairs.hom_ext ?_ ?_
        · simp [members, hc₀, fibreMap]
        · simp [members, hc₁, fibreMap]
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.id_comp,
            ← cancel_mono (fibre q (NFin.pt n)).ι, Category.assoc, fibreMap,
            Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hc₀]
        · rw [Category.assoc, lift_snd, Category.id_comp,
            ← cancel_mono (fibre q (NFin.pt n)).ι, Category.assoc, fibreMap,
            Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hc₁]
    have key : fibreMap Φ (toMembers_proj hR hΦ₀) (NFin.pt n) = e.hom ≫
        Limits.Pi.lift (fun c : ULift.{u} (Fin 2) => G c.down) ≫ split ≫ inv members := by
      rw [← cancel_mono members]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst, Pi.lift_π,
          ← cancel_mono (fibre q (NFin.pt n)).ι, Category.assoc e.hom, hGR]
        simp [fibreMap, hΦ₀]
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd, Pi.lift_π,
          ← cancel_mono (fibre q (NFin.pt n)).ι, Category.assoc e.hom, hGR]
        simp [fibreMap, hΦ₁]
    have := hpart.1
    have := hpart.2.1
    have : Quasicategory (U ⊗ U : SSet.{u}) := quasicategory_of_iso (asIso split)
    have := hsrc.1
    have : Quasicategory (fibre (doubledProj q) (NFin.pt n) : SSet.{u}) := quasicategory_fibre _ _
    rw [key]
    exact (isEquivalence_of_isIso e.hom).comp
      (hpart.comp ((isEquivalence_of_isIso split).comp (isEquivalence_of_isIso (inv members))))
  rintro r rfl hr hc hfib
  exact isEquivalence_of_fibrewise htgt hr hc hfib

end Segal

/-- Natural equivalence over the base is carried along maps over pointed sets. -/
theorem areNaturallyEquivalentOver_comp {X Y : SSet.{u}} {r : X ⟶ NFin.{u}} {s : Y ⟶ NFin.{u}}
    [InnerFibration s] {f g : K ⟶ X} (φ : X ⟶ Y) (hφ : φ ≫ s = r)
    (h : AreNaturallyEquivalentOver r f g) : AreNaturallyEquivalentOver s (f ≫ φ) (g ≫ φ) :=
  InfinityCat.AreNaturallyEquivalentOver.comp_of_comm h φ (𝟙 _) (by rw [Category.comp_id, hφ])

/-- The pushforwards along the projections, as one map to pairs. -/
theorem exists_toMembers (hq : IsSymmetricMonoidal q) :
    ∃ (R : Fin 2 → (doubledObjects q ⟶ V)) (Φ : doubledObjects q ⟶ memberPairs q),
      (∀ k, IsPushforward q (doubledProj q) (copyProj k) (pullback.fst _ _) (R k)) ∧
      Φ ≫ memberPairs.left q = R 0 ∧ Φ ≫ memberPairs.right q = R 1 ∧
      IsEquivalenceOver (doubledProj q) (memberPairs.proj q) Φ := by
  choose R hR using fun k => exists_isPushforward (b := doubledProj q) hq.isCoCartesianFibration
    (copyProj.{u} k) (d := pullback.fst q (indexMap FinPtd.double.{u})) pullback.condition
  obtain ⟨Φ, hΦ₀, hΦ₁, -⟩ :=
    memberPairs.exists_pair ((hR 0).comp_target) ((hR 1).comp_target)
  exact ⟨R, Φ, hR, hΦ₀, hΦ₁, (isEquivalence_toMembers hq hR hΦ₀ hΦ₁).isEquivalenceOver
    (isCoCartesianFibration_doubledProj hq) (isCoCartesianFibration_memberPairs hq)
    (toMembers_proj hR hΦ₀)⟩

/-- **Pairings exist**, and keep the coCartesian edges that both maps keep. -/
theorem exists_isPairing (hq : IsSymmetricMonoidal q) {a a' : K ⟶ V} (ha : a ≫ q = b)
    (ha' : a' ≫ q = b) : ∃ d, IsPairing q b d a a' ∧ ∀ e : K _⦋1⦌,
      IsCoCartesianEdge q (a.app _ e) → IsCoCartesianEdge q (a'.app _ e) →
        IsCoCartesianEdge q (d.app _ e) := by
  obtain ⟨R, Φ, hR, hΦ₀, hΦ₁, hΦ, J, hJ, -, hJΦ⟩ := exists_toMembers hq
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have hP := isCoCartesianFibration_memberPairs hq
  have := hP.1
  obtain ⟨w, hw₀, hw₁, hwp⟩ := memberPairs.exists_pair ha ha'
  have hb : (w ≫ J) ≫ doubledProj q = b := by rw [Category.assoc, hJ, hwp]
  have hwJ : AreNaturallyEquivalentOver (memberPairs.proj q) (w ≫ J ≫ Φ) (w ≫ 𝟙 _) :=
    have : Quasicategory (memberPairs q) := quasicategory_of_innerFibration (memberPairs.proj q)
    hJΦ.precomp_of_quasicategory w
  rw [Category.comp_id] at hwJ
  have h0 := areNaturallyEquivalentOver_comp (s := q) _ (memberPairs.left_comp q) hwJ
  have h1 := areNaturallyEquivalentOver_comp (s := q) _ (memberPairs.right_comp q) hwJ
  simp only [Category.assoc, hΦ₀, hΦ₁, hw₀, hw₁] at h0 h1
  have p := fun k => (hR k).precomp (w ≫ J)
  rw [hb] at p
  refine ⟨(w ≫ J) ≫ pullback.fst _ _, ⟨(p 0).congr_target hc (by rw [Category.assoc]; exact h0),
    (p 1).congr_target hc (by rw [Category.assoc]; exact h1)⟩, fun e he he' => ?_⟩
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hwe : IsCoCartesianEdge (memberPairs.proj q) (w.app _ e) :=
    isCoCartesianEdge_memberPairs (by rw [← NatTrans.comp_app_apply, hw₀]; exact he)
      (by rw [← NatTrans.comp_app_apply, hw₁]; exact he')
  have hbase : IsCoCartesianEdge (memberPairs.proj q) ((w ≫ J ≫ Φ).app _ e) :=
    (hwJ.isCoCartesianEdge_app_iff hP e).2 hwe
  rw [NatTrans.comp_app_apply]
  refine isCoCartesianEdge_doubled_fst hq
    ((isEquivalence_toMembers hq hR hΦ₀ hΦ₁).isCoCartesianEdge_of_map hΦ
      (isCoCartesianFibration_doubledProj hq) hP
      (fun d hd => isCoCartesianEdge_toMembers hq hR hΦ₀ hΦ₁ hd) _ ?_)
  exact hbase

/-- Maps to pairs with naturally equivalent members are naturally equivalent. -/
theorem areNaturallyEquivalentOver_memberPairs (hq : IsSymmetricMonoidal q)
    {f g : K ⟶ memberPairs q} (hf : f ≫ memberPairs.proj q = b)
    (h₀ : AreNaturallyEquivalentOver q (f ≫ memberPairs.left q) (g ≫ memberPairs.left q))
    (h₁ : AreNaturallyEquivalentOver q (f ≫ memberPairs.right q) (g ≫ memberPairs.right q)) :
    AreNaturallyEquivalentOver (memberPairs.proj q) f g := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := (isCoCartesianFibration_memberPairs hq).1
  have : Quasicategory (memberPairs q) := quasicategory_of_innerFibration (memberPairs.proj q)
  obtain ⟨H₀, a₀, a₁, aq, ai⟩ := h₀.exists_invertibleTransformation
  obtain ⟨H₁, c₀, c₁, cq, ci⟩ := h₁.exists_invertibleTransformation
  rw [Category.assoc, memberPairs.left_comp, hf] at aq
  rw [Category.assoc, memberPairs.right_comp, hf] at cq
  obtain ⟨H, hH₀, hH₁, hHp⟩ := memberPairs.exists_pair aq cq
  refine areNaturallyEquivalentOver_of_transformation H
    (memberPairs.hom_ext (by rw [Category.assoc, hH₀, a₀]) (by rw [Category.assoc, hH₁, c₀]))
    (memberPairs.hom_ext (by rw [Category.assoc, hH₀, a₁]) (by rw [Category.assoc, hH₁, c₁]))
    (by rw [hHp, hf]) fun k => ?_
  have hedge : IsCoCartesianEdge (memberPairs.proj q)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
    refine isCoCartesianEdge_memberPairs ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hH₀]
      exact isCoCartesianEdge_of_isInvertibleEdge hc.1 (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (ai k))
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hH₁]
      exact isCoCartesianEdge_of_isInvertibleEdge hc.1 (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (ci k))
  have hdeg : (memberPairs.proj q).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) =
      NFin.{u}.σ 0 (b.app _ k) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hHp, component_fst_comp]
  obtain ⟨I⟩ := hedge.invStruct_of_degenerate hdeg
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Pairings are unique** up to natural equivalence over the base. -/
theorem IsPairing.unique (hq : IsSymmetricMonoidal q) {d d' a a' : K ⟶ V}
    (h : IsPairing q b d a a') (h' : IsPairing q b d' a a') :
    AreNaturallyEquivalentOver q d d' := by
  obtain ⟨R, Φ, hR, hΦ₀, hΦ₁, hΦ, J, hJ, hΦJ, -⟩ := exists_toMembers hq
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hD := isCoCartesianFibration_doubledProj hq
  have := hD.1
  have : Quasicategory (doubledObjects q) := quasicategory_of_innerFibration (doubledProj q)
  let D := pullback.lift d b h.1.comp_source
  let D' := pullback.lift d' b h'.1.comp_source
  have hproj : ∀ {x : K ⟶ V} (hx : x ≫ q = b ≫ indexMap FinPtd.double) (k : Fin 2),
      IsPushforward q b (copyProj k) x (pullback.lift x b hx ≫ R k) := fun hx k => by
    have := (hR k).precomp (pullback.lift _ b hx)
    rwa [pullback.lift_fst, pullback.lift_snd] at this
  have e₀ := ((hproj h.1.comp_source 0).unique hc h.1).trans_of_nerve
    (h'.1.unique hc (hproj h'.1.comp_source 0))
  have e₁ := ((hproj h.1.comp_source 1).unique hc h.2).trans_of_nerve
    (h'.2.unique hc (hproj h'.1.comp_source 1))
  have hDΦ : AreNaturallyEquivalentOver (memberPairs.proj q) (D ≫ Φ) (D' ≫ Φ) :=
    areNaturallyEquivalentOver_memberPairs hq (b := b)
      (by rw [Category.assoc, hΦ, pullback.lift_snd])
      (by rw [Category.assoc, Category.assoc, hΦ₀]; exact e₀)
      (by rw [Category.assoc, Category.assoc, hΦ₁]; exact e₁)
  have hDJ := areNaturallyEquivalentOver_comp (s := doubledProj q) J hJ hDΦ
  have k₀ := hΦJ.precomp_of_quasicategory D
  have k₁ := hΦJ.precomp_of_quasicategory D'
  rw [Category.comp_id] at k₀ k₁
  rw [Category.assoc, Category.assoc] at hDJ
  have hDD : AreNaturallyEquivalentOver (doubledProj q) D D' :=
    (k₀.trans_of_nerve hDJ).trans_of_nerve k₁.symm_of_nerve
  have := InfinityCat.AreNaturallyEquivalentOver.comp_of_comm hDD (pullback.fst q _)
    (indexMap FinPtd.double.{u}) pullback.condition
  rwa [pullback.lift_fst, pullback.lift_fst] at this

end FieldTheoryResults.DefectTriple
