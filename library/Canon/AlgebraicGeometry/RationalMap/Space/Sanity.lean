import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran
import Canon.AlgebraicGeometry.RationalMap.Space
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace AlgebraicGeometry
namespace Prestack

open AffineScheme

variable {X B : Scheme.{u}}

/-- Over a test scheme with a point `t`, an empty curve admits no rational maps at all: the domain
of such a map would contain a point above `t`, and this point would project to the empty curve.
Catalogue: rt-def-space-rational-maps. -/
theorem isEmpty_rationalMaps_of_isEmpty
    (q : X ⟶ B) [IsEmpty X]
    (Z : Over B) (T : AffineOver B)
    (t : forgetToScheme.obj T.left) :
    IsEmpty ((rationalMaps q Z).obj (op T)) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨ρ, -⟩ := Quot.exists_rep m
  obtain ⟨x, -⟩ := ρ.1.2 t
  exact ‹IsEmpty X›.false (pullback.snd T.hom q x)

/-- There is at most one rational map into the terminal target `B`: each one is the germ of the
structure map, which is defined on all of `T ×_B X`.
Catalogue: rt-def-space-rational-maps. -/
theorem subsingleton_rationalMaps_self
    (q : X ⟶ B) (T : AffineOver B) :
    Subsingleton
      ((rationalMaps q (Over.mk (𝟙 B))).obj (op T)) := by
  refine ⟨fun m n => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep m
  obtain ⟨b, rfl⟩ := Quot.exists_rep n
  -- a map over `B` into `B` is a restriction of the global structure map
  have key (W : (pullback T.hom q).Opens) (g : W.toScheme ⟶ B)
      (hg : g ≫ 𝟙 B = W.ι ≫ pullback.fst T.hom q ≫ T.hom) :
      ∃ le : W ≤ ⊤, g = (pullback T.hom q).homOfLE le ≫
        (⊤ : (pullback T.hom q).Opens).ι ≫ pullback.fst T.hom q ≫ T.hom := by
    refine ⟨le_top, ((Category.comp_id g).symm.trans hg).trans ?_⟩
    simp
  have total : ∀ t : forgetToScheme.obj T.left,
      ∃ x ∈ (⊤ : (pullback T.hom q).Opens), pullback.fst T.hom q x = t := by
    intro t
    obtain ⟨x, -, hx⟩ := a.1.2 t
    exact ⟨x, trivial, hx⟩
  let c : RationalMapRep q (Over.mk (𝟙 B)) (fun R W => ∀ r : forgetToScheme.obj R.left,
      ∃ x ∈ W, pullback.fst R.hom q x = r) T :=
    ⟨⟨⊤, total⟩,
      ⟨(⊤ : (pullback T.hom q).Opens).ι ≫ pullback.fst T.hom q ≫ T.hom, by simp⟩⟩
  refine Eq.trans (b := Quot.mk _ c) (Eq.symm (Quot.sound ?_)) (Quot.sound ?_)
  · exact key a.1.1 a.2.1 a.2.2
  · exact key b.1.1 b.2.1 b.2.2

/-- For the identity curve `𝟙 B`, a globally defined map `T ×_B B → Z` over `B` can be recovered
from its class as a rational map.
Catalogue: rt-def-space-rational-maps. -/
theorem rationalMaps_id_mk_injective
    (Z : Over B) (T : AffineOver B)
    (full : ∀ t : forgetToScheme.obj T.left, ∃ x ∈ (⊤ : (pullback T.hom (𝟙 B)).Opens),
      pullback.fst T.hom (𝟙 B) x = t)
    (g k : (⊤ : (pullback T.hom (𝟙 B)).Opens).toScheme ⟶ Z.left)
    (hg : g ≫ Z.hom =
      (⊤ : (pullback T.hom (𝟙 B)).Opens).ι ≫ pullback.fst T.hom (𝟙 B) ≫ T.hom)
    (hk : k ≫ Z.hom =
      (⊤ : (pullback T.hom (𝟙 B)).Opens).ι ≫ pullback.fst T.hom (𝟙 B) ≫ T.hom)
    (e : (Quot.mk _ ⟨⟨⊤, full⟩, ⟨g, hg⟩⟩ :
        (rationalMaps (𝟙 B) Z).obj (op T)) =
      Quot.mk _ ⟨⟨⊤, full⟩, ⟨k, hk⟩⟩) :
    g = k := by
  -- the first projection from a base change of an identity is injective on points
  have inj (V W : Scheme.{u}) (φ : V ⟶ W) (x y : ↥(pullback φ (𝟙 W)))
      (hxy : pullback.fst φ (𝟙 W) x = pullback.fst φ (𝟙 W) y) : x = y := by
    have comm : 𝟙 V ≫ φ = φ ≫ 𝟙 W := by
      rw [Category.id_comp, Category.comp_id]
    have back : pullback.fst φ (𝟙 W) ≫ pullback.lift (𝟙 V) φ comm = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.condition, Category.comp_id,
          Category.id_comp]
    have ret (z : ↥(pullback φ (𝟙 W))) :
        pullback.lift (𝟙 V) φ comm (pullback.fst φ (𝟙 W) z) = z := by
      rw [← Scheme.Hom.comp_apply, back] <;> rfl
    rw [← ret x, hxy, ret y]
  -- hence an admissible open is the whole scheme
  have whole (W : (pullback T.hom (𝟙 B)).Opens)
      (hW : ∀ t : forgetToScheme.obj T.left, ∃ x ∈ W, pullback.fst T.hom (𝟙 B) x = t) :
      ⊤ ≤ W := fun x _ => by
    obtain ⟨y, hy, hyx⟩ := hW (pullback.fst T.hom (𝟙 B) x)
    have same : y = x := inj _ B T.hom y x hyx
    exact same ▸ hy
  -- so every representative restricts to a global map, and this only depends on the germ
  let ev : RationalMapRep (𝟙 B) Z (fun R W => ∀ r : forgetToScheme.obj R.left,
        ∃ x ∈ W, pullback.fst R.hom (𝟙 B) x = r) T →
      ((⊤ : (pullback T.hom (𝟙 B)).Opens).toScheme ⟶ Z.left) :=
    fun r => (pullback T.hom (𝟙 B)).homOfLE (whole r.1.1 r.1.2) ≫ r.2.1
  have out := congrArg (Quot.lift ev fun r r' hr => by
    rcases hr with ⟨le, hc⟩
    simp [ev, hc]) e
  simpa [ev] using out

/-- The naive prestack of rational maps is the space of rational maps. Indeed an open meets every
geometric fibre if and only if it meets the fibre over every point.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem naiveRationalMaps_eq_rationalMaps
    (q : X ⟶ B) (Z : Over B) :
    naiveRationalMaps q Z =
      rationalMaps q Z := by
  unfold naiveRationalMaps
  unfold rationalMaps
  congr 1
  funext T W
  apply propext
  constructor
  · intro geo s
    -- a geometric point with image `s`
    obtain ⟨τ, hτ⟩ : ∃ τ : Spec (CommRingCat.of
          (AlgebraicClosure ((forgetToScheme.obj T.left).residueField s))) ⟶
        forgetToScheme.obj T.left, ∀ y, τ y = s :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap ((forgetToScheme.obj T.left).residueField s)
          (AlgebraicClosure ((forgetToScheme.obj T.left).residueField s)))) ≫
        (forgetToScheme.obj T.left).fromSpecResidueField s,
        fun y => by rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]⟩
    obtain ⟨z⟩ := geo _ τ
    have hz := congrArg (fun ψ : pullback τ (W.ι ≫ pullback.fst T.hom q) ⟶
      forgetToScheme.obj T.left => ψ z) pullback.condition
    simp only [Scheme.Hom.comp_apply] at hz
    exact ⟨W.ι (pullback.snd τ (W.ι ≫ pullback.fst T.hom q) z),
      W.range_ι.subset ⟨_, rfl⟩, hz.symm.trans (hτ _)⟩
  · intro pts K _ _ τ
    obtain ⟨x, hxW, hx⟩ := pts (τ (IsLocalRing.closedPoint K))
    obtain ⟨y, rfl⟩ : x ∈ Set.range W.ι := W.range_ι.symm.subset hxW
    have meet : τ (IsLocalRing.closedPoint K) = (W.ι ≫ pullback.fst T.hom q) y := by
      rw [Scheme.Hom.comp_apply]
      exact hx.symm
    obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := τ) (g := W.ι ≫ pullback.fst T.hom q) (IsLocalRing.closedPoint K) y meet
    exact ⟨z⟩

/-- The naive prestack with terminal target `B` has at most one point over each test scheme. This
is the statement for the space of rational maps, carried over along the equality of the two.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem subsingleton_naiveRationalMaps_self
    (q : X ⟶ B) (T : AffineOver B) :
    Subsingleton
      ((naiveRationalMaps q (Over.mk (𝟙 B))).obj (op T)) := by
  rw [naiveRationalMaps_eq_rationalMaps]
  exact subsingleton_rationalMaps_self q T

/-- The naive Grassmannian of an empty curve has no points over a test scheme with a point `t`,
because the trivialisation would be a rational map out of an empty curve.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem isEmpty_naiveGrassmannian_of_isEmpty
    (q : X ⟶ B) [IsEmpty X]
    (G : Over X) [GrpObj G]
    (T : AffineOver B) (t : forgetToScheme.obj T.left) :
    IsEmpty (NaiveGrassmannian q G T) := by
  refine ⟨fun a => ?_⟩
  have void : IsEmpty
      ((naiveRationalMaps q ((Over.map q).obj a.torsor.tot)).obj (op T)) := by
    rw [naiveRationalMaps_eq_rationalMaps]
    exact isEmpty_rationalMaps_of_isEmpty q _ T t
  exact void.false a.triv

/-- A section `σ` of a `G`-bundle `E` on `T ×_B X`, taken over some `j : V → T ×_B X`,
is a morphism over `B`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem NaiveGrassmannian.section_comp_hom
    (q : X ⟶ B) (G : Over X) [GrpObj G] {T : AffineOver B}
    (E : Scheme.Torsor G (Over.mk (pullback.snd T.hom q)))
    {V : Scheme.{u}} (j : V ⟶ pullback T.hom q)
    (σ : V ⟶ E.tot.left) (hσ : σ ≫ E.proj.left = j) :
    σ ≫ ((Over.map q).obj E.tot).hom =
      j ≫ pullback.fst T.hom q ≫ T.hom := by
  rw [Over.map_obj_hom, ← Over.w E.proj]
  rw [Category.assoc, reassoc_of% hσ]
  exact congrArg (j ≫ ·) pullback.condition.symm

/-- Points of the naive Grassmannian depend on the trivialisation only through its germ:
restricting `σ : W → E` to a smaller admissible open `W'` gives the same point.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem NaiveGrassmannian.mk_restrict_eq
    (q : X ⟶ B) (G : Over X) [GrpObj G] {T : AffineOver B}
    (E : Scheme.Torsor G (Over.mk (pullback.snd T.hom q)))
    (W W' : (pullback T.hom q).Opens)
    (hW : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (t : Spec (.of k) ⟶ forgetToScheme.obj T.left),
        Nonempty ↑(pullback t (W.ι ≫ pullback.fst T.hom q)))
    (hW' : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (t : Spec (.of k) ⟶ forgetToScheme.obj T.left),
        Nonempty ↑(pullback t (W'.ι ≫ pullback.fst T.hom q)))
    (le : W' ≤ W)
    (σ : W.toScheme ⟶ E.tot.left)
    (hσ : σ ≫ E.proj.left = W.ι) :
    (⟨E,
      Quot.mk _ ⟨⟨W', hW'⟩,
        ⟨(pullback T.hom q).homOfLE le ≫ σ,
          NaiveGrassmannian.section_comp_hom q G E W'.ι _
            ((Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) hσ).trans <| Scheme.homOfLE_ι _ _)⟩⟩,
      ⟨_, rfl,
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) hσ).trans <| Scheme.homOfLE_ι _ _⟩⟩ :
      NaiveGrassmannian q G T) =
    ⟨E,
      Quot.mk _ ⟨⟨W, hW⟩,
        ⟨σ, NaiveGrassmannian.section_comp_hom q G E W.ι σ hσ⟩⟩,
      ⟨_, rfl, hσ⟩⟩ := by
  congr 1
  exact Eq.symm (Quot.sound ⟨le, rfl⟩)

/-- In the fibred category, restricting the trivialisation `σ : W → E` of a point of the naive
Grassmannian to a smaller admissible open `W'` gives an isomorphic object.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem NaiveGrassmannian.nonempty_iso_restrict
    (q : X ⟶ B) (G : Over X) [GrpObj G] {T : AffineOver B}
    (E : Scheme.Torsor G (Over.mk (pullback.snd T.hom q)))
    (W W' : (pullback T.hom q).Opens)
    (hW : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (t : Spec (.of k) ⟶ forgetToScheme.obj T.left),
        Nonempty ↑(pullback t (W.ι ≫ pullback.fst T.hom q)))
    (hW' : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (t : Spec (.of k) ⟶ forgetToScheme.obj T.left),
        Nonempty ↑(pullback t (W'.ι ≫ pullback.fst T.hom q)))
    (le : W' ≤ W)
    (σ : W.toScheme ⟶ E.tot.left)
    (hσ : σ ≫ E.proj.left = W.ι) :
    Nonempty
      ((⟨T, ⟨E,
          Quot.mk _ ⟨⟨W', hW'⟩,
            ⟨(pullback T.hom q).homOfLE le ≫ σ,
              NaiveGrassmannian.section_comp_hom q G E W'.ι _
                ((Category.assoc _ _ _).trans <|
                  (congrArg (_ ≫ ·) hσ).trans <| Scheme.homOfLE_ι _ _)⟩⟩,
          ⟨_, rfl,
            (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) hσ).trans <| Scheme.homOfLE_ι _ _⟩⟩⟩ :
          NaiveGrassmannian.Total q G) ≅
        ⟨T, ⟨E,
          Quot.mk _ ⟨⟨W, hW⟩,
            ⟨σ, NaiveGrassmannian.section_comp_hom q G E W.ι σ hσ⟩⟩,
          ⟨_, rfl, hσ⟩⟩⟩) := by
  have same := NaiveGrassmannian.mk_restrict_eq q G E W W' hW hW' le σ hσ
  exact ⟨eqToIso (congrArg (NaiveGrassmannian.Total.mk T) same)⟩

/-- The trivialisation of a point of the naive Grassmannian is a rational section: followed by the
bundle projection it is the germ of the identity of `T ×_B X`. Here `T ×_B X` is assumed to meet
every geometric fibre.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem NaiveGrassmannian.comp_proj_triv
    (q : X ⟶ B) (G : Over X) [GrpObj G]
    {T : AffineOver B} (a : NaiveGrassmannian q G T)
    (whole : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (t : Spec (.of k) ⟶ forgetToScheme.obj T.left),
        Nonempty ↑(pullback t
          ((⊤ : (pullback T.hom q).Opens).ι ≫ pullback.fst T.hom q))) :
    naiveRationalMapsComp
        ((Over.map q).map a.torsor.proj) T a.triv =
      Quot.mk _ ⟨⟨⊤, whole⟩,
        ⟨(⊤ : (pullback T.hom q).Opens).ι, by
          rw [Over.map_obj_hom]
          exact congrArg (_ ≫ ·)
            pullback.condition.symm⟩⟩ := by
  obtain ⟨ρ, hρ, sec⟩ := a.triv_section
  rw [← hρ]
  exact Eq.symm
    (Quot.sound ⟨le_top, sec.trans (Scheme.homOfLE_ι _ _).symm⟩)

/-- The definition is not vacuous: if `G → X` is flat and locally of finite presentation, and every
geometric fibre over `T` is met by `T ×_B X`, then the naive Grassmannian has a point over `T`,
given by the trivial `G`-bundle together with its unit section.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
theorem nonempty_naiveGrassmannian
    (q : X ⟶ B) (G : Over X) [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (T : AffineOver B)
    (whole : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (t : Spec (.of k) ⟶ forgetToScheme.obj T.left),
        Nonempty ↑(pullback t
          ((⊤ : (pullback T.hom q).Opens).ι ≫ pullback.fst T.hom q))) :
    Nonempty (NaiveGrassmannian q G T) := by
  have sec : ((⊤ : (pullback T.hom q).Opens).ι ≫
        Scheme.Torsor.unitSection G (Over.mk (pullback.snd T.hom q))) ≫
      (Scheme.Torsor.trivial G (Over.mk (pullback.snd T.hom q))).proj.left =
        (⊤ : (pullback T.hom q).Opens).ι := by
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Scheme.Torsor.unitSection_proj G _)).trans (Category.comp_id _)
  refine ⟨⟨Scheme.Torsor.trivial G (Over.mk (pullback.snd T.hom q)),
    Quot.mk _ ⟨⟨⊤, whole⟩,
      ⟨(⊤ : (pullback T.hom q).Opens).ι ≫
          Scheme.Torsor.unitSection G (Over.mk (pullback.snd T.hom q)),
        NaiveGrassmannian.section_comp_hom q G _ _ _ sec⟩⟩,
    ⟨_, rfl, sec⟩⟩⟩

namespace NaiveGrassmannian

/-- Given a point `x = (P, α)` and an endomorphism `φ` of `P` over `T ×_B X`, composing the
trivialisation with `φ` yields the point `(P, φ ∘ α)`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev translate
    {q : X ⟶ B} {G : Over X} [GrpObj G]
    {T : AffineOver B} (x : NaiveGrassmannian q G T)
    (φ : x.torsor.tot ⟶ x.torsor.tot)
    (hφ : φ ≫ x.torsor.proj = x.torsor.proj) :
    NaiveGrassmannian q G T where
  torsor := x.torsor
  triv := naiveRationalMapsComp ((Over.map q).map φ) T x.triv
  triv_section := by
    obtain ⟨ρ, hρ, sec⟩ := x.triv_section
    refine ⟨_, congrArg (naiveRationalMapsComp ((Over.map q).map φ) T) hρ, ?_⟩
    change (ρ.2.1 ≫ φ.left) ≫ x.torsor.proj.left = ρ.1.1.ι
    rw [Category.assoc, ← Over.comp_left, hφ]
    exact sec

/-- Every equivariant automorphism `φ` of `P` over `T ×_B X` defines a morphism from
`(P, α)` to `(P, φ ∘ α)` lying over `𝟙 T`; the square is cartesian because `φ` is an isomorphism.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def Hom.ofAut
    {q : X ⟶ B} {G : Over X} [GrpObj G]
    {T : AffineOver B} (x : NaiveGrassmannian q G T)
    (φ : x.torsor.tot ⟶ x.torsor.tot)
    [hτi : IsIso φ] [hτm : IsModHom G φ]
    (hφ : φ ≫ x.torsor.proj = x.torsor.proj) :
    Hom q G x (x.translate φ hφ) where
  base := 𝟙 T
  tot := φ
  isPullback := by
    have onBase : ranBaseChange q (𝟙 T) = 𝟙 _ := by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [ranBaseChange, CostructuredArrow.id_left, CategoryTheory.Functor.map_id,
          pullback.map_id, Category.id_comp]
    have onOver : (Over.homMk (ranBaseChange q (𝟙 T))
        ((pullback.lift_snd _ _ _).trans
          (Category.comp_id _)) :
        Over.mk (pullback.snd T.hom q) ⟶
          Over.mk (pullback.snd T.hom q)) = 𝟙 _ :=
      Over.OverMorphism.ext onBase
    rw [onOver]
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    exact hφ.trans (Category.comp_id _).symm
  triv_comp := by
    rw [op_id]
    rw [CategoryTheory.Functor.map_id]
    rfl

section MulRight

open scoped MonObj
open CartesianMonoidalCategory
open MonoidalCategory

variable {Y : Scheme.{u}}
variable (G V : Over Y) [GrpObj G]
variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- A section `s : V → G` acts on the trivial torsor `G ×_Y V` from the right, by the
formula `(h, v) ↦ (h · s(v), v)`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def mulRight (s : V ⟶ G) :
    (Scheme.Torsor.trivial G V).tot ⟶
      (Scheme.Torsor.trivial G V).tot :=
  lift (fst G V * (snd G V ≫ s)) (snd G V)

/-- Multiplying on the right is a map over `V`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
lemma mulRight_proj (s : V ⟶ G) :
    mulRight G V s ≫ (Scheme.Torsor.trivial G V).proj =
      (Scheme.Torsor.trivial G V).proj :=
  lift_snd (fst G V * (snd G V ≫ s)) (snd G V)

/-- Right multiplication by `s` is an isomorphism; right multiplication by `s⁻¹` undoes it.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
instance (s : V ⟶ G) : IsIso (mulRight G V s) := by
  refine ⟨lift (fst G V * (snd G V ≫ s)⁻¹) (snd G V), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    all_goals
      simp only [Scheme.Torsor.trivial, mulRight,
        comp_lift, MonObj.comp_mul, lift_fst, GrpObj.comp_inv,
        lift_snd_assoc, mul_assoc, mul_inv_cancel,
        mul_one, lift_snd, lift_fst_snd, Category.id_comp]
  · apply CartesianMonoidalCategory.hom_ext
    all_goals
      simp only [Scheme.Torsor.trivial, mulRight,
        comp_lift, MonObj.comp_mul, lift_fst,
        lift_snd_assoc, mul_assoc, inv_mul_cancel,
        mul_one, lift_snd, lift_fst_snd, Category.id_comp]

/-- Since `G` acts on the left, right multiplication is equivariant.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
instance (s : V ⟶ G) : IsModHom G (mulRight G V s) where
  smul_hom := by
    suffices swap :
        ((α_ G G V).inv ≫ μ ▷ V) ≫ lift (fst G V * (snd G V ≫ s)) (snd G V) =
          G ◁ lift (fst G V * (snd G V ≫ s)) (snd G V) ≫ ((α_ G G V).inv ≫ μ ▷ V) from swap
    apply CartesianMonoidalCategory.hom_ext
    all_goals
      simp only [MonObj.mul_eq_mul, comp_lift,
        MonObj.comp_mul, Category.assoc, whiskerRight_fst,
        associator_inv_fst_fst, associator_inv_fst_snd, whiskerRight_snd_assoc,
        associator_inv_snd_assoc, mul_assoc,
        whiskerRight_snd, associator_inv_snd, lift_fst, lift_snd,
        whiskerLeft_fst, whiskerLeft_snd_assoc]

end MulRight

namespace GmModel

/-- The field `ℚ`, viewed in the category of commutative rings.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is the affine line.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure map `𝔸¹_ℚ → Spec ℚ`, which plays the role of the curve.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the Hopf algebra of functions on `𝔾_m`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a scheme over `Spec ℚ`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rw [Flat.SpecMap_iff]
    refine RingHom.flat_algebraMap_iff.mpr ?_
    infer_instance
  exact flat

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have finPres : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rewrite [LocallyOfFinitePresentation.SpecMap_iff]
    refine RingHom.finitePresentation_algebraMap.mpr ?_
    refine Algebra.FinitePresentation.of_finiteType.mp ?_
    infer_instance
  exact finPres

/-- `𝔾_m × 𝔸¹ → 𝔸¹`, the base change of `𝔾_m` to the affine line.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- The base `B = Spec ℚ` itself, taken as the test scheme `S`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev testS :
    AffineOver (Spec ringQ) :=
  CostructuredArrow.mk
    (Y := AffineScheme.Spec.obj (op ringQ))
    (𝟙 (Spec ringQ))

/-- The fibre product `S ×_B X`, a copy of `𝔸¹_ℚ`, as a scheme over `X`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev curveS :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd testS.hom affineLine)

/-- `E⁰`, the trivial torsor under `𝔾_m` on `S ×_B X`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev trivialGm :
    Scheme.Torsor gmA1 curveS :=
  Scheme.Torsor.trivial gmA1 curveS

/-- A scheme has at most one map to `Spec ℚ`, because a ring receives at most one
homomorphism from `ℚ`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
lemma hom_specQ_ext {V : Scheme.{0}}
    (a b : V ⟶ Spec ringQ) : a = b := by
  apply ext_of_isAffine
  refine (cancel_epi (Scheme.ΓSpecIso ringQ).inv).1 ?_
  refine CommRingCat.hom_ext ?_
  exact RingHom.ext_rat _ _

/-- The function `x` on `S ×_B X = 𝔸¹_ℚ`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def coord : Γ(curveS.left, ⊤) :=
  (pullback.snd testS.hom affineLine).appTop
    ((Scheme.ΓSpecIso ringA1).inv Polynomial.X)

/-- The locus in `S ×_B X` where `x` is invertible, that is, `𝔸¹_ℚ − {0}`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev punctured :
    curveS.left.Opens :=
  curveS.left.basicOpen coord

/-- Restricted to any open `V` inside `𝔸¹_ℚ − {0}`, the function `x` becomes a unit.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
lemma isUnit_coord
    (V : curveS.left.Opens) (hV : V ≤ punctured) :
    IsUnit (V.ι.appTop coord) := by
  let R := V.toScheme
  have everywhere : R.basicOpen (V.ι.appTop coord) = ⊤ := by
    rewrite [← Scheme.preimage_basicOpen_top]
    exact top_unique ((Scheme.Opens.ι_preimage_self V).symm.le.trans
      (Scheme.Hom.preimage_mono _ hV))
  have mem : ∀ r : R, r ∈ R.basicOpen (V.ι.appTop coord) := fun r => by
    rw [everywhere]; trivial
  exact RingedSpace.isUnit_of_isUnit_germ R.toRingedSpace ⊤ _
    (fun r _ => (Scheme.mem_basicOpen_top R _ r).1 (mem r))

/-- Over an open `V ⊆ 𝔸¹_ℚ − {0}` the coordinate is a unit, hence a map to `𝔾_m`; this is
the section `t` of `E⁰` that it defines.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def coordSection
    (V : curveS.left.Opens) (hV : V ≤ punctured) :
    V.toScheme ⟶ trivialGm.tot.left :=
  let consts : ℚ →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso ringQ).inv ≫
      (V.ι ≫ curveS.hom ≫ affineLine).appTop).hom
  let subst : ringGm ⟶ Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (LaurentPolynomial.eval₂ consts (isUnit_coord V hV).unit)
  let unitMap : V.toScheme ⟶ Spec ringGm := V.toScheme.toSpecΓ ≫ Spec.map subst
  let unitMapA1 : V.toScheme ⟶ gmA1.left :=
    pullback.lift unitMap (V.ι ≫ curveS.hom) (hom_specQ_ext _ _)
  pullback.lift unitMapA1 V.ι (pullback.lift_snd _ _ _)

/-- Projecting `t` down to `S ×_B X` gives the inclusion of `V`, so `t` is a section.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
lemma coordSection_proj
    (V : curveS.left.Opens) (hV : V ≤ punctured) :
    coordSection V hV ≫ trivialGm.proj.left = V.ι := by
  change _ ≫
    (CartesianMonoidalCategory.snd gmA1 curveS).left = _
  rw [Over.snd_left, coordSection]
  exact pullback.lift_snd _ _ _

instance :
    IsIso testS.hom :=
  inferInstanceAs (IsIso (𝟙 (Spec ringQ)))

/-- The point of `𝔸¹_ℚ` given by the zero ideal of `ℚ[x]`, i.e. its generic point.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def genericA1 : Spec ringA1 :=
  (⟨⊥, Ideal.isPrime_bot⟩ :
    PrimeSpectrum (Polynomial ℚ))

/-- The same generic point, transported to `S ×_B X` along the isomorphism with `𝔸¹_ℚ`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def genericPt : curveS.left :=
  inv (pullback.snd testS.hom affineLine) genericA1

/-- The coordinate does not vanish at the generic point.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
lemma genericPt_mem :
    genericPt ∈ punctured := by
  let pr := pullback.snd testS.hom affineLine
  have image : pr genericPt = genericA1 := by
    rw [genericPt, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  rw [punctured, coord]
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  change pr genericPt ∈ PrimeSpectrum.basicOpen Polynomial.X
  rw [image]
  exact fun vanish => Polynomial.X_ne_zero vanish

/-- For every geometric point `Spec k → S`, the fibre of `S ×_B X → S` over it meets
`𝔸¹_ℚ − {0}`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
lemma punctured_admissible
    (k : Type) [Field k] [IsAlgClosed k]
    (s : Spec (.of k) ⟶ AffineScheme.forgetToScheme.obj testS.left) :
    Nonempty ↑(pullback s
      (punctured.ι ≫ pullback.fst testS.hom affineLine)) := by
  have inRange : genericPt ∈ Set.range punctured.ι := by
    rw [Scheme.Opens.range_ι]
    exact genericPt_mem
  obtain ⟨η, -⟩ := inRange
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := s) (g := punctured.ι ≫ pullback.fst testS.hom affineLine)
    (show Spec (.of k) from (default : PrimeSpectrum k)) η
    (Subsingleton.elim
      (α := PrimeSpectrum ℚ) _ _)
  exact ⟨z⟩

/-- The trivial torsor `E⁰` trivialised by the germ `t` of the coordinate on
`𝔸¹_ℚ − {0}`, as a point `(E⁰, t)` of the naive Grassmannian.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def coordPoint :
    NaiveGrassmannian affineLine gmA1 testS where
  torsor := trivialGm
  triv :=
    Quot.mk _
      ⟨⟨punctured, punctured_admissible⟩,
        ⟨coordSection punctured le_rfl,
          NaiveGrassmannian.section_comp_hom
            affineLine gmA1 trivialGm punctured.ι _
            (coordSection_proj punctured le_rfl)⟩⟩
  triv_section :=
    ⟨_, rfl, coordSection_proj punctured le_rfl⟩

/-- Evaluation `ℚ[t, t⁻¹] → ℚ` at `t = 2`, which is the rational point `2` of `𝔾_m`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ)
      (Units.mk0 2 two_ne_zero)

/-- The section of `𝔾_m × 𝔸¹` over `S ×_B X` that takes the value `2` everywhere.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def constTwo : curveS ⟶ gmA1 :=
  Over.homMk
    (pullback.lift
      (curveS.hom ≫ affineLine ≫ Spec.map evalTwo)
      curveS.hom (hom_specQ_ext _ _))
    (pullback.lift_snd _ _ _)

/-- MODEL (non-degenerate). Take `G = 𝔾_m` and the curve `X = 𝔸¹_ℚ`. Scaling by `2` gives a
morphism `(E⁰, t) → (E⁰, 2·t)` in the naive Grassmannian, lying over the identity of `Spec ℚ`.
On the total space `E⁰ = 𝔾_m × 𝔸¹_ℚ` it is multiplication by the constant section `2` of
`𝔾_m × 𝔸¹`, hence different from the identity. Multiplying on the right commutes with the left
action, which gives equivariance (for the commutative group `𝔾_m` the two sides agree anyway), and
the square is cartesian because the map is invertible and covers the identity. The germ of `t` is
sent to the germ of `2·t`.
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def coordHomTwo :
    Hom affineLine gmA1 coordPoint
    (coordPoint.translate (mulRight gmA1 curveS constTwo) (mulRight_proj gmA1 curveS constTwo)) :=
  Hom.ofAut coordPoint (mulRight gmA1 curveS constTwo) (mulRight_proj gmA1 curveS constTwo)
    (hτi := inferInstanceAs (IsIso <| mulRight gmA1 curveS constTwo))
    (hτm := inferInstanceAs (IsModHom gmA1 <| mulRight gmA1 curveS constTwo))

end GmModel

end NaiveGrassmannian

end AlgebraicGeometry.Prestack
