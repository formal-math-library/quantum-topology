import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.ColimitSkeleta.GluingMem
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.PrRLimits.PullbackPresentable
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Affine opens of fibre products by paths

Let `P`, `Q` and `R` be upward closed sets of points of left fibrations `X`, `U` and `V` over a
base with pushouts and an initial object, each with a strongly initial point, and let `f` and `g`
carry `P` and `Q` into `R`.  Then the points of the fibre product by paths whose projections lie
in `P` and `Q` have a strongly initial one: no separation of `V` is needed, as only paths inside
`R` occur.  It is obtained by pushouts from the three initial points, so it lies over every set of
vertices of the base that is closed under pushouts and holds the initial object and their images.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_pairsIn`: pairs over the base.
* `DerivedGeometry.exists_isStronglyInitial_pathsIn`: fibre products by paths.
* `DerivedGeometry.exists_isStronglyInitial_pairsIn_mem`,
  `DerivedGeometry.exists_isStronglyInitial_pathsIn_mem`: where they lie.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {B : SSet.{u}} [Quasicategory B]

section Mem

variable (Φ : Set (B _⦋0⦌))
  (hΦ : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ B, (∀ i, σ.app _ i ∈ Φ) →
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧ (altSlice.forget σ).app _ c ∈ Φ)
  {o : B _⦋0⦌} (ho : IsStronglyInitial o) (hoΦ : o ∈ Φ)

include hΦ ho hoΦ

/-- Pairs over the base of points of two corepresented left fibrations are corepresented, by a
point over `Φ` if the two are. -/
theorem exists_isStronglyInitial_pairsIn_mem {X U : SSet.{u}} {p : X ⟶ B} {q : U ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {P : Set (X _⦋0⦌)} {Q : Set (U _⦋0⦌)}
    (hPu : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQu : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hP : ∃ a : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌,
      IsStronglyInitial a ∧ p.app _ a.1 ∈ Φ)
    (hQ : ∃ b : (InfinityCat.fullSubcomplex U Q : SSet.{u}) _⦋0⦌,
      IsStronglyInitial b ∧ q.app _ b.1 ∈ Φ) :
    ∃ w : (InfinityCat.fullSubcomplex (pullback p q)
        {z | (pullback.fst p q).app _ z ∈ P ∧ (pullback.snd p q).app _ z ∈ Q} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w ∧ (pullback.fst p q ≫ p).app _ w.1 ∈ Φ := by
  obtain ⟨a, ha, haΦ⟩ := hP
  obtain ⟨b, hb, hbΦ⟩ := hQ
  obtain ⟨a₀, b₀, h, ha₀, -⟩ := exists_isPullback_fullSubcomplex_ι (IsPullback.of_hasPullback p q) P Q
  obtain ⟨w, hw, hwΦ⟩ := exists_isStronglyInitial_of_isPullback_mem Φ hΦ
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι P hPu) hp)
    (MorphismProperty.id_mem leftHornInclusions.{u}.rlp B)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι Q hQu) hq)
    (Category.comp_id _) (Category.comp_id _)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι Q hQu) hq)
    ha ho hb h haΦ hoΦ hbΦ
  refine ⟨w, hw, ?_⟩
  rw [reassoc_of% ha₀] at hwΦ
  exact hwΦ

/-- **Affine opens of fibre products by paths.**  The points with projections in corepresented
parts that map into one corepresented part of the base of the product are corepresented, by a
point over `Φ` if the three parts are. -/
theorem exists_isStronglyInitial_pathsIn_mem {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    {P : Set (X.left _⦋0⦌)} {Q : Set (U.left _⦋0⦌)} {R : Set (V.left _⦋0⦌)}
    (hPu : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQu : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hRu : ∀ x y, Edge x y → x ∈ R → y ∈ R)
    (hPR : ∀ x ∈ P, f.left.app _ x ∈ R) (hQR : ∀ x ∈ Q, g.left.app _ x ∈ R)
    (hP : ∃ a : (InfinityCat.fullSubcomplex X.left P : SSet.{u}) _⦋0⦌,
      IsStronglyInitial a ∧ X.hom.app _ a.1 ∈ Φ)
    (hQ : ∃ b : (InfinityCat.fullSubcomplex U.left Q : SSet.{u}) _⦋0⦌,
      IsStronglyInitial b ∧ U.hom.app _ b.1 ∈ Φ)
    (hR : ∃ c : (InfinityCat.fullSubcomplex V.left R : SSet.{u}) _⦋0⦌,
      IsStronglyInitial c ∧ V.hom.app _ c.1 ∈ Φ) :
    ∃ w : (InfinityCat.fullSubcomplex (pathFibreProduct f g).left
        {z | (pathFibreProduct.fst f g).left.app _ z ∈ P ∧
          (pathFibreProduct.snd f g).left.app _ z ∈ Q} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w ∧ (pathFibreProduct f g).hom.app _ w.1 ∈ Φ := by
  -- pairs of points in `R`, and paths between them
  let CR : Set ((pullback V.hom V.hom) _⦋0⦌) :=
    {z | (pullback.fst V.hom V.hom).app _ z ∈ R ∧ (pullback.snd V.hom V.hom).app _ z ∈ R}
  let PR : Set ((VerticalPath V.hom) _⦋0⦌) := (VerticalPath.ends V.hom).app _ ⁻¹' CR
  have hCu : ∀ x y, Edge x y → x ∈ CR → y ∈ CR := fun x y e hx =>
    ⟨hRu _ _ (e.map _) hx.1, hRu _ _ (e.map _) hx.2⟩
  obtain ⟨e₂, he₂, he₂Φ⟩ := exists_isStronglyInitial_pairsIn_mem Φ hΦ ho hoΦ hV hV hRu hRu hR hR
  have hPR' : PR = (VerticalPath.source V.hom).app _ ⁻¹' R := by
    refine Set.ext fun h => ?_
    have h₀ : (pullback.fst V.hom V.hom).app _ ((VerticalPath.ends V.hom).app _ h) =
        (VerticalPath.source V.hom).app _ h :=
      congrArg (fun m : VerticalPath V.hom ⟶ V.left => m.app _ h)
        (VerticalPath.ends_fst V.hom)
    have h₁ : (pullback.snd V.hom V.hom).app _ ((VerticalPath.ends V.hom).app _ h) =
        (VerticalPath.target V.hom).app _ h :=
      congrArg (fun m : VerticalPath V.hom ⟶ V.left => m.app _ h)
        (VerticalPath.ends_snd V.hom)
    refine ⟨fun hh => show (VerticalPath.source V.hom).app _ h ∈ R from h₀ ▸ hh.1,
      fun hh => ⟨h₀.symm ▸ hh, h₁.symm ▸ hRu _ _ (Edge.mk _
        (δ_one_component (VerticalPath.ev V.hom) h) (δ_zero_component (VerticalPath.ev V.hom) h))
        hh⟩⟩
  obtain ⟨c, hc, hcΦ⟩ := hR
  have hsrc := MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (isPullback_fullMap (VerticalPath.source V.hom) hPR').flip hV.rlp_monomorphisms_source
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialFibrations hsrc
  let d := sec.app _ c
  have hdc : (InfinityCat.fullMap (VerticalPath.source V.hom)
      fun _ hx => hPR'.subset hx).app _ d = c :=
    congrArg (fun φ => φ.app (op ⦋0⦌) c) hsec
  have hd : IsStronglyInitial d :=
    (isStronglyInitial_app_iff_of_trivialFibration hsrc d).1 (hdc.symm ▸ hc)
  -- the pairs of points in `P` and `Q`, mapped to the pairs in `R`
  let AW : Set ((pullback X.hom U.hom) _⦋0⦌) :=
    {z | (pullback.fst X.hom U.hom).app _ z ∈ P ∧ (pullback.snd X.hom U.hom).app _ z ∈ Q}
  have hAu : ∀ x y, Edge x y → x ∈ AW → y ∈ AW := fun x y e hx =>
    ⟨hPu _ _ (e.map _) hx.1, hQu _ _ (e.map _) hx.2⟩
  have hAC : ∀ z ∈ AW, (imagesOfPair f g).app _ z ∈ CR := by
    intro z hz
    have e₀ : (pullback.fst V.hom V.hom).app _ ((imagesOfPair f g).app _ z) =
        f.left.app _ ((pullback.fst X.hom U.hom).app _ z) :=
      congrArg (fun m : pullback X.hom U.hom ⟶ V.left => m.app _ z) (pullback.lift_fst _ _ _)
    have e₁ : (pullback.snd V.hom V.hom).app _ ((imagesOfPair f g).app _ z) =
        g.left.app _ ((pullback.snd X.hom U.hom).app _ z) :=
      congrArg (fun m : pullback X.hom U.hom ⟶ V.left => m.app _ z) (pullback.lift_snd _ _ _)
    exact ⟨e₀ ▸ hPR _ hz.1, e₁ ▸ hQR _ hz.2⟩
  let q := (InfinityCat.fullSubcomplex _ CR).ι ≫ pullback.fst V.hom V.hom ≫ V.hom
  have hq : leftFibrations q := MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
    (leftFibrations_fullSubcomplex_ι CR hCu) (leftFibrations_diagonalObj hV)
  have := quasicategory_of_leftFibrations hq
  let G := InfinityCat.fullMap (imagesOfPair f g) hAC
  have hG : G ≫ q = (InfinityCat.fullSubcomplex _ AW).ι ≫ pullback.fst X.hom U.hom ≫ X.hom := by
    simp only [G, q, ← Category.assoc, fullMap_ι]
    simp only [Category.assoc, imagesOfPair, pullback.lift_fst_assoc]
    rw [Over.w f]
  obtain ⟨a, ha, haΦ⟩ := exists_isStronglyInitial_pairsIn_mem Φ hΦ ho hoΦ hX hU hPu hQu hP hQ
  let π := InfinityCat.fullMap (P := PR) (Q := CR) (VerticalPath.ends V.hom) fun _ h => h
  have hπ : leftFibrations π := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    (isPullback_fullMap (VerticalPath.ends V.hom) rfl).flip hV.leftFibrations_ends
  have hdΦ : (π ≫ q).app _ d ∈ Φ := by
    have e : π ≫ q = InfinityCat.fullMap (VerticalPath.source V.hom)
        (fun _ hx => hPR'.subset hx) ≫ (InfinityCat.fullSubcomplex V.left R).ι ≫ V.hom := by
      simp only [π, q, ← Category.assoc, fullMap_ι]
      simp only [Category.assoc]
      rw [← Category.assoc (VerticalPath.ends V.hom), VerticalPath.ends_fst]
      rfl
    rw [e, NatTrans.comp_app_apply, hdc]
    exact hcΦ
  -- identify the fibre product
  have sq : IsPullback (pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom))
      (pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom)) (imagesOfPair f g)
      (VerticalPath.ends V.hom) := IsPullback.of_hasPullback _ _
  obtain ⟨a₀, b₀, h, ha₀, -⟩ := exists_isPullback_fullSubcomplex_ι sq AW PR
  have h' : IsPullback a₀ b₀ G π := isPullback_of_comp_mono (by
    rwa [show G ≫ (InfinityCat.fullSubcomplex _ CR).ι = _ from fullMap_ι _ _,
      show π ≫ (InfinityCat.fullSubcomplex _ CR).ι = _ from fullMap_ι _ _])
  obtain ⟨v, hv, hvΦ⟩ := exists_isStronglyInitial_of_isPullback_mem Φ hΦ
    (hG.symm ▸ MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι AW hAu) (leftFibrations.fst_comp_pullback hX hU))
    hq (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hπ hq) rfl rfl hπ ha he₂ hd h'
    (by rw [hG]; exact haΦ) he₂Φ hdΦ
  rw [hG, reassoc_of% ha₀] at hvΦ
  have hset : {z : (pathFibreProduct f g).left _⦋0⦌ |
      (pathFibreProduct.fst f g).left.app _ z ∈ P ∧
        (pathFibreProduct.snd f g).left.app _ z ∈ Q} =
      {z | (pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom)).app _ z ∈ AW ∧
        (pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom)).app _ z ∈ PR} := by
    refine Set.ext fun z => ⟨fun hz => ⟨hz, ?_⟩, fun hz => hz.1⟩
    have e : (VerticalPath.ends V.hom).app _
          ((pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom)).app _ z) =
        (imagesOfPair f g).app _
          ((pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom)).app _ z) :=
      congrArg (fun m : pullback (imagesOfPair f g) (VerticalPath.ends V.hom) ⟶
        pullback V.hom V.hom => m.app _ z) pullback.condition.symm
    exact show (VerticalPath.ends V.hom).app _ _ ∈ CR from e.symm ▸ hAC _ hz
  rw [hset]
  exact ⟨v, hv, hvΦ⟩

end Mem

omit [Quasicategory B] in
/-- With all pushouts the set of all vertices is closed under them. -/
theorem spanColimit_univ
    (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
    (σ : pushout intervalZero.{u} intervalZero.{u} ⟶ B)
    (_ : ∀ i, σ.app (op ⦋0⦌) i ∈ (Set.univ : Set (B _⦋0⦌))) :
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧
      (altSlice.forget σ).app _ c ∈ (Set.univ : Set (B _⦋0⦌)) :=
  let ⟨c, hc⟩ := hasColimitsOfShape_iff_altSlice.1 hpush σ
  ⟨c, hc, trivial⟩

variable (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
  (ho : ∃ o : B _⦋0⦌, IsStronglyInitial o)

include hpush ho

/-- Pairs over the base of points of two corepresented left fibrations are corepresented. -/
theorem exists_isStronglyInitial_pairsIn {X U : SSet.{u}} {p : X ⟶ B} {q : U ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {P : Set (X _⦋0⦌)} {Q : Set (U _⦋0⦌)}
    (hPu : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQu : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hP : ∃ a : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌, IsStronglyInitial a)
    (hQ : ∃ b : (InfinityCat.fullSubcomplex U Q : SSet.{u}) _⦋0⦌, IsStronglyInitial b) :
    ∃ w : (InfinityCat.fullSubcomplex (pullback p q)
        {z | (pullback.fst p q).app _ z ∈ P ∧ (pullback.snd p q).app _ z ∈ Q} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w :=
  let ⟨_, ho⟩ := ho
  let ⟨a, ha⟩ := hP
  let ⟨b, hb⟩ := hQ
  let ⟨w, hw, _⟩ := exists_isStronglyInitial_pairsIn_mem Set.univ (spanColimit_univ hpush) ho
    trivial hp hq hPu hQu ⟨a, ha, trivial⟩ ⟨b, hb, trivial⟩
  ⟨w, hw⟩

/-- **Affine opens of fibre products by paths.**  The points with projections in corepresented
parts that map into one corepresented part of the base of the product are corepresented. -/
theorem exists_isStronglyInitial_pathsIn {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    {P : Set (X.left _⦋0⦌)} {Q : Set (U.left _⦋0⦌)} {R : Set (V.left _⦋0⦌)}
    (hPu : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQu : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hRu : ∀ x y, Edge x y → x ∈ R → y ∈ R)
    (hPR : ∀ x ∈ P, f.left.app _ x ∈ R) (hQR : ∀ x ∈ Q, g.left.app _ x ∈ R)
    (hP : ∃ a : (InfinityCat.fullSubcomplex X.left P : SSet.{u}) _⦋0⦌, IsStronglyInitial a)
    (hQ : ∃ b : (InfinityCat.fullSubcomplex U.left Q : SSet.{u}) _⦋0⦌, IsStronglyInitial b)
    (hR : ∃ c : (InfinityCat.fullSubcomplex V.left R : SSet.{u}) _⦋0⦌, IsStronglyInitial c) :
    ∃ w : (InfinityCat.fullSubcomplex (pathFibreProduct f g).left
        {z | (pathFibreProduct.fst f g).left.app _ z ∈ P ∧
          (pathFibreProduct.snd f g).left.app _ z ∈ Q} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w :=
  let ⟨_, ho⟩ := ho
  let ⟨a, ha⟩ := hP
  let ⟨b, hb⟩ := hQ
  let ⟨c, hc⟩ := hR
  let ⟨w, hw, _⟩ := exists_isStronglyInitial_pathsIn_mem Set.univ (spanColimit_univ hpush) ho
    trivial f g hX hU hV hPu hQu hRu hPR hQR ⟨a, ha, trivial⟩ ⟨b, hb, trivial⟩ ⟨c, hc, trivial⟩
  ⟨w, hw⟩


end DerivedGeometry
