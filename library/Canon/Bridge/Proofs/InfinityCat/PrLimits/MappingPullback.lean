import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConePoint
import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection

/-!
# Mapping objects into a pullback along an isofibration

Maps into a strict pullback of infinity-categories along an isofibration form the pullback of
the mapping spaces, and composition with the isofibration is a Kan fibration of them.  The same
holds of the accessible maps preserving small limits when a map into the pullback is one exactly
when its two composites are.

## Main results

* `InfinityCat.CatObj.isPullback_eHomWhiskerLeft`, `InfinityCat.CatObj.fibration_eHomWhiskerLeft`.
* `InfinityCat.PresentableObjR.isPullback_eHomWhiskerLeft`,
  `InfinityCat.PresentableObjR.fibration_eHomWhiskerLeft`.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory MonoidalClosed Opposite
  Limits HomotopicalAlgebra

open SSet.modelCategoryQuillen

namespace InfinityCat

/-- Subcomplexes of the corners of a pullback form a pullback when the one at the corner consists
of what lies in the other two. -/
theorem isPullback_subcomplex {P M C B : SSet.{u}} {a : P ⟶ M} {b : P ⟶ C} {f : M ⟶ B} {g : C ⟶ B}
    (sq : IsPullback a b f g) {P₀ : P.Subcomplex} {M₀ : M.Subcomplex} {C₀ : C.Subcomplex}
    {B₀ : B.Subcomplex} {a₀ : (P₀ : SSet.{u}) ⟶ M₀} {b₀ : (P₀ : SSet.{u}) ⟶ C₀}
    {f₀ : (M₀ : SSet.{u}) ⟶ B₀} {g₀ : (C₀ : SSet.{u}) ⟶ B₀} (ha : a₀ ≫ M₀.ι = P₀.ι ≫ a)
    (hb : b₀ ≫ C₀.ι = P₀.ι ≫ b) (hf : f₀ ≫ B₀.ι = M₀.ι ≫ f) (hg : g₀ ≫ B₀.ι = C₀.ι ≫ g)
    (hP : ∀ d z, a.app d z ∈ M₀.obj d → b.app d z ∈ C₀.obj d → z ∈ P₀.obj d) :
    IsPullback a₀ b₀ f₀ g₀ := by
  refine IsPullback.of_isLimit' ⟨by
      rw [← cancel_mono B₀.ι, Category.assoc, Category.assoc, hf, hg, reassoc_of% ha,
        reassoc_of% hb, sq.w]⟩
    (PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift
      (sq.lift (s.fst ≫ M₀.ι) (s.snd ≫ C₀.ι)
        (by rw [Category.assoc, Category.assoc, ← hf, ← hg, reassoc_of% s.condition]))
      ?_) (fun s => ?_) (fun s => ?_) fun s m hm₁ hm₂ => ?_)
  · rintro d _ ⟨y, rfl⟩
    refine hP d _ ?_ ?_
    · rw [← NatTrans.comp_app_apply, sq.lift_fst]
      exact (s.fst.app d y).2
    · rw [← NatTrans.comp_app_apply, sq.lift_snd]
      exact (s.snd.app d y).2
  · rw [← cancel_mono M₀.ι, Category.assoc, ha]
    exact (Subcomplex.lift_ι_assoc _ _ _).trans (sq.lift_fst _ _ _)
  · rw [← cancel_mono C₀.ι, Category.assoc, hb]
    exact (Subcomplex.lift_ι_assoc _ _ _).trans (sq.lift_snd _ _ _)
  · rw [← cancel_mono P₀.ι]
    refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
    refine sq.hom_ext ?_ ?_
    · rw [sq.lift_fst, ← hm₁, Category.assoc, Category.assoc, ← ha]
    · rw [sq.lift_snd, ← hm₂, Category.assoc, Category.assoc, ← hb]

/-- A Kan fibration restricts to full parts that are unions of components of its source. -/
theorem fibration_inf_fullSubcomplex {S R : SSet.{u}} {A : S.Subcomplex} {B : R.Subcomplex}
    (φ : (A : SSet.{u}) ⟶ B) [Fibration φ] {U : Set (S _⦋0⦌)} {V : Set (R _⦋0⦌)}
    (ψ : ((A ⊓ fullSubcomplex S U : S.Subcomplex) : SSet.{u}) ⟶
      ((B ⊓ fullSubcomplex R V : R.Subcomplex) : SSet.{u}))
    (hψ : ψ ≫ Subcomplex.homOfLE inf_le_left = Subcomplex.homOfLE inf_le_left ≫ φ)
    (hU : ∀ e : (A : SSet.{u}) _⦋1⦌, S.δ 1 e.1 ∈ U ↔ S.δ 0 e.1 ∈ U) : Fibration ψ := by
  rw [modelCategoryQuillen.fibration_iff]
  intro S' R' i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {σ τ} sq => ?_⟩
  have sq' : CommSq (σ ≫ Subcomplex.homOfLE inf_le_left)
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι φ
      (τ ≫ Subcomplex.homOfLE inf_le_left) := ⟨by
    rw [Category.assoc, ← hψ, reassoc_of% sq.w]⟩
  let l := sq'.lift
  have hl : (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ l ≫ A.ι =
      σ ≫ (A ⊓ fullSubcomplex S U).ι := by
    rw [← Category.assoc, sq'.fac_left, Category.assoc]
    rfl
  have hmem : ∀ v : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌, (l ≫ A.ι).app _ v.1 ∈ U := fun v => by
    rw [← vertex_mem_fullSubcomplex_iff (P := U)]
    have e : (l ≫ A.ι).app _ v.1 = (σ.app _ v).1 :=
      congrArg (fun φ : (Λ[n + 1, k] : SSet.{u}) ⟶ S => φ.app _ v) hl
    exact e ▸ (σ.app _ v).2.2
  have hle : Subcomplex.range (l ≫ A.ι) ≤ A ⊓ fullSubcomplex S U := by
    refine le_inf (by rintro d _ ⟨y, rfl⟩; exact (l.app d y).2) (range_le_fullSubcomplex _ fun y => ?_)
    rcases n with _ | n
    · let e : (A : SSet.{u}) _⦋1⦌ := l.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
      have he : ∀ j : Fin 2, (l ≫ A.ι).app _ (stdSimplex.obj₀Equiv.symm j) =
          S.δ j.rev e.1 := fun j => by
        change _ = S.δ j.rev ((l ≫ A.ι).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
        rw [← SSet.δ_naturality_apply]
        refine congrArg _ (SSet.stdSimplex.ext _ _ fun i => ?_)
        fin_cases i
        fin_cases j <;> rfl
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ≠ k := exists_ne k
      have hv : (stdSimplex.obj₀Equiv.symm k : (Δ[1] : SSet.{u}) _⦋0⦌) ∈
          (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := by
        rw [mem_horn_iff]
        refine Set.ne_univ_iff_exists_notMem _ |>.2 ⟨j₀, ?_⟩
        rintro (⟨i, hi⟩ | h)
        · exact hj₀ hi.symm
        · exact hj₀ h
      have hk := hmem ⟨_, hv⟩
      rw [he] at hk ⊢
      fin_cases j <;> fin_cases k <;> first
        | exact hk
        | exact (hU e).1 hk
        | exact (hU e).2 hk
    · exact hmem ⟨y, by rw [horn_obj_zero]; trivial⟩
  refine ⟨⟨⟨Subcomplex.lift _ hle, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (A ⊓ fullSubcomplex S U).ι, Category.assoc, Subcomplex.lift_ι, hl]
  · rw [← cancel_mono (B ⊓ fullSubcomplex R V).ι]
    have h := sq'.fac_right =≫ B.ι
    have hA : Subcomplex.lift (l ≫ A.ι) hle ≫ Subcomplex.homOfLE inf_le_left = l := by
      rw [← cancel_mono A.ι, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    have h' : (Subcomplex.lift (l ≫ A.ι) hle ≫ ψ) ≫ (B ⊓ fullSubcomplex R V).ι =
        (l ≫ φ) ≫ B.ι := by
      rw [← Subcomplex.homOfLE_ι (inf_le_left : B ⊓ fullSubcomplex R V ≤ B), Category.assoc,
        reassoc_of% hψ, reassoc_of% hA]
      rfl
    rw [h', h, Category.assoc]
    rfl

/-- A family of maps into a pullback along an inner fibration lies in the core when its
composites do. -/
theorem mem_core_of_isPullback (T : SSet.{u}) {P M C E : SSet.{u}} [Quasicategory M]
    [Quasicategory E] {a : P ⟶ M} {b : P ⟶ C} {f : M ⟶ E} {g : C ⟶ E} (hg : InnerFibration g)
    (sq : IsPullback a b f g) {d : SimplexCategoryᵒᵖ} (z : ((ihom T).obj P).obj d)
    (ha : ((ihom T).map a).app d z ∈ (core ((ihom T).obj M)).obj d)
    (hb : ((ihom T).map b).app d z ∈ (core ((ihom T).obj C)).obj d) :
    z ∈ (core ((ihom T).obj P)).obj d := fun e => by
  have := hg
  refine IsInvertibleEdge.of_isPullback (f := (ihom T).map f) (g := (ihom T).map g) inferInstance
    (sq.map (ihom T)) _ ?_ ?_
  · exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply ((ihom T).map a) e.op z).symm
      (ha e)
  · exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply ((ihom T).map b) e.op z).symm
      (hb e)

namespace CatObj

variable (T : CatObj.{u}) {A B : CatObj.{u}}

/-- Composition with a map is composition of maps, on simplices. -/
theorem eHomWhiskerLeft_eq_postcomp (g : A ⟶ B) :
    eHomWhiskerLeft SSet T g = postcomp T g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact (CoherentNerve.eHomWhiskerLeft_app T g d x).trans (postcomp_app T g d x).symm

/-- Composition with a map, in all maps. -/
theorem eHomWhiskerLeft_ι (g : A ⟶ B) :
    eHomWhiskerLeft SSet T g ≫ (mappingSpace T B).ι =
      (mappingSpace T A).ι ≫ (ihom T.carrier).map (g : A.carrier ⟶ B.carrier) := by
  rw [eHomWhiskerLeft_eq_postcomp]
  rfl

/-- **Mapping spaces into a pullback along an isofibration form a pullback.** -/
theorem isPullback_eHomWhiskerLeft {P M C E : CatObj.{u}} {a : P ⟶ M} {b : P ⟶ C} {f : M ⟶ E}
    {g : C ⟶ E} (hg : InnerFibration (X := C.carrier) (Y := E.carrier) g)
    (sq : IsPullback (C := SSet.{u}) (P := P.carrier) (X := M.carrier) (Y := C.carrier)
      (Z := E.carrier) a b f g) :
    IsPullback (eHomWhiskerLeft SSet T a) (eHomWhiskerLeft SSet T b) (eHomWhiskerLeft SSet T f)
      (eHomWhiskerLeft SSet T g) := by
  exact isPullback_subcomplex (sq.map (ihom T.carrier)) (eHomWhiskerLeft_ι T a)
    (eHomWhiskerLeft_ι T b) (eHomWhiskerLeft_ι T f) (eHomWhiskerLeft_ι T g)
    fun _ z ha hb => mem_core_of_isPullback T.carrier hg sq z ha hb

/-- **Composition with an isofibration is a Kan fibration of mapping spaces.** -/
theorem fibration_eHomWhiskerLeft {g : A ⟶ B}
    (hg : IsIsofibration (C := A.carrier) (D := B.carrier) g) :
    Fibration (eHomWhiskerLeft SSet T g) := by
  have := hg.2.2.1
  rw [eHomWhiskerLeft_eq_postcomp]
  refine fibration_coreMap_ihom_map (g : A.carrier ⟶ B.carrier) (fun a e ha he => ?_) T.carrier
  obtain ⟨I⟩ := he
  obtain ⟨a', e', ⟨I'⟩, he'⟩ := hg.2.2.2 a _ (Edge.mk e ha rfl) ⟨I.ofEq rfl⟩
  exact ⟨e'.edge, e'.src_eq, he', ⟨I'.ofEq rfl⟩⟩

end CatObj

namespace PresentableObjR

variable (T : PresentableObjR.{w, u}) {A B : PresentableObjR.{w, u}}

/-- Composition with a map, in all mapping spaces. -/
theorem eHomWhiskerLeft_homOfLE (g : A ⟶ B) :
    eHomWhiskerLeft SSet T g ≫ Subcomplex.homOfLE (inf_le_left : mappingSpace T B ≤ _) =
      Subcomplex.homOfLE (inf_le_left : mappingSpace T A ≤ _) ≫
        eHomWhiskerLeft SSet (forget.{w, u}.obj T)
          (Y := forget.{w, u}.obj A) (Y' := forget.{w, u}.obj B) g.1 := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  have h1 := congrArg Subtype.val (CoherentNerve.eHomWhiskerLeft_app T g d x)
  have h2 := congrArg Subtype.val (CoherentNerve.eHomWhiskerLeft_app (forget.{w, u}.obj T)
    (Y := forget.{w, u}.obj A) (Y' := forget.{w, u}.obj B) g.1 d
    ((Subcomplex.homOfLE (inf_le_left : mappingSpace T A ≤ _)).app d x))
  exact h1.trans (h2.trans rfl).symm

/-- Composition with a map, in all maps. -/
theorem eHomWhiskerLeft_ι (g : A ⟶ B) :
    eHomWhiskerLeft SSet T g ≫ (mappingSpace T B).ι =
      (mappingSpace T A).ι ≫ (ihom T.carrier).map g.1 := by
  have h := CatObj.eHomWhiskerLeft_ι (forget.{w, u}.obj T) (A := forget.{w, u}.obj A)
    (B := forget.{w, u}.obj B) g.1
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h' := congrArg Subtype.val (congrArg (fun φ => φ.app d x) (eHomWhiskerLeft_homOfLE T g))
  exact h'.trans (congrArg (fun φ => φ.app d
    ((Subcomplex.homOfLE (inf_le_left : mappingSpace T A ≤ _)).app d x)) h)

/-- The map of a vertex of the maps into `M`, composed with `a`. -/
theorem homEquiv'_symm_map (T : SSet.{u}) {M N : SSet.{u}} (a : M ⟶ N)
    (z : ((ihom T).obj M) _⦋0⦌) :
    (homEquiv' T N).symm (((ihom T).map a).app _ z) = (homEquiv' T M).symm z ≫ a := by
  rfl

/-- Being a morphism of `PrR` is constant on the components of the mapping spaces of
infinity-categories. -/
theorem isRightMap_iff_of_edge {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (e : (core (sHom X Y) : SSet.{u}) _⦋1⦌) :
    IsRightMap.{w} ((homEquiv' X Y).symm ((sHom X Y).δ 1 e.1)) ↔
      IsRightMap.{w} ((homEquiv' X Y).symm ((sHom X Y).δ 0 e.1)) := by
  have h := CatTransfer.areNaturallyEquivalent_of_edge
    (X := (⟨X, inferInstance⟩ : SSet.QCat.{u})) (Y := (⟨Y, inferInstance⟩ : SSet.QCat.{u}))
    (f := (homEquiv' X Y).symm ((sHom X Y).δ 1 e.1))
    (g := (homEquiv' X Y).symm ((sHom X Y).δ 0 e.1)) e
    (Subtype.ext ((homEquiv' X Y).apply_symm_apply _).symm)
    (Subtype.ext ((homEquiv' X Y).apply_symm_apply _).symm)
  exact ⟨IsRightMap.of_areNaturallyEquivalent h, IsRightMap.of_areNaturallyEquivalent h.symm⟩

/-- **Composition with an isofibration is a Kan fibration of mapping spaces of `PrR`.** -/
theorem fibration_eHomWhiskerLeft {g : A ⟶ B}
    (hg : IsIsofibration (C := A.carrier) (D := B.carrier) g.1) :
    Fibration (eHomWhiskerLeft SSet T g) := by
  have := CatObj.fibration_eHomWhiskerLeft (forget.{w, u}.obj T)
    (A := forget.{w, u}.obj A) (B := forget.{w, u}.obj B) (g := g.1) hg
  exact @fibration_inf_fullSubcomplex _ _ _ _ _ this _ _ _ (eHomWhiskerLeft_homOfLE T g)
    isRightMap_iff_of_edge

/-- **Mapping spaces of `PrR` into a pullback form a pullback** when a map into it is a morphism
exactly when its composites are. -/
theorem isPullback_eHomWhiskerLeft {P M C E : PresentableObjR.{w, u}} {a : P ⟶ M} {b : P ⟶ C}
    {f : M ⟶ E} {g : C ⟶ E} (hg : InnerFibration g.1)
    (sq : IsPullback a.1 b.1 f.1 g.1)
    (hP : ∀ (Z : SSet.{u}) [Quasicategory Z] (z : Z ⟶ P.carrier),
      IsRightMap.{w} z ↔ IsRightMap.{w} (z ≫ a.1) ∧ IsRightMap.{w} (z ≫ b.1)) :
    IsPullback (eHomWhiskerLeft SSet T a) (eHomWhiskerLeft SSet T b) (eHomWhiskerLeft SSet T f)
      (eHomWhiskerLeft SSet T g) := by
  refine isPullback_subcomplex (sq.map (ihom T.carrier)) (eHomWhiskerLeft_ι T a)
    (eHomWhiskerLeft_ι T b) (eHomWhiskerLeft_ι T f) (eHomWhiskerLeft_ι T g)
    fun d z ha hb => ⟨mem_core_of_isPullback T.carrier hg sq z ha.1 hb.1, fun v => ?_⟩
  refine (hP T.carrier _).2 ⟨?_, ?_⟩
  · have h := ha.2 v
    change IsRightMap.{w} ((homEquiv' _ _).symm _) at h
    erw [← NatTrans.naturality_apply] at h
    exact Eq.mp (congrArg IsRightMap.{w}
      (homEquiv'_symm_map T.carrier a.1 _)) h
  · have h := hb.2 v
    change IsRightMap.{w} ((homEquiv' _ _).symm _) at h
    erw [← NatTrans.naturality_apply] at h
    exact Eq.mp (congrArg IsRightMap.{w}
      (homEquiv'_symm_map T.carrier b.1 _)) h

end PresentableObjR

end InfinityCat
