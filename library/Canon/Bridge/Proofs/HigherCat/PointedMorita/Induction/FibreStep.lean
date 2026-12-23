import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Fibre
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Iterated
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Adjoints for higher cells in homotopy fibres

A class of maps of uple simplicial spaces which is closed, up to levelwise weak equivalences,
under pullback-hom maps in the first direction gives adjoints for the cells of all degrees in the
underlying n-fold Segal spaces of its homotopy fibres, once it gives them in degree one.

## Main results

* `HigherCat.Bridge.exists_eqvGen_homSpace_fibre`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_fibre`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A map of maps by levelwise weak homotopy equivalences of diagrams of Kan complexes. -/
abbrev ArrowLink (f g : Arrow (NUpleSimplicialSpace.{u} n)) : Prop :=
  ((∀ K, SSet.KanComplex (f.left.obj K)) ∧ ∀ K, SSet.KanComplex (f.right.obj K)) ∧
    ((∀ K, SSet.KanComplex (g.left.obj K)) ∧ ∀ K, SSet.KanComplex (g.right.obj K)) ∧
      ∃ a : f ⟶ g, (∀ K, IsWeakEquivalence (a.left.app K)) ∧ ∀ K, IsWeakEquivalence (a.right.app K)

/-- Maps of cospans by weak homotopy equivalences give weak homotopy equivalences of levelwise
homotopy fibre products. -/
theorem isWeakEquivalence_hoPullbackFunctor_map_app {J : Type*} [Category J]
    {F G H F' G' H' : J ⥤ SSet.{u}} [∀ K, SSet.KanComplex (F.obj K)]
    [∀ K, SSet.KanComplex (G.obj K)] [∀ K, SSet.KanComplex (H.obj K)]
    [∀ K, SSet.KanComplex (F'.obj K)] [∀ K, SSet.KanComplex (G'.obj K)]
    [∀ K, SSet.KanComplex (H'.obj K)] {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'} (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (K : J)
    (ha : IsWeakEquivalence (a.app K)) (hb : IsWeakEquivalence (b.app K))
    (hc : IsWeakEquivalence (c.app K)) :
    IsWeakEquivalence ((hoPullbackFunctor.map a b c h₁ h₂).app K) :=
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ha hb hc (congrArg (fun t => t.app K) h₁)
    (congrArg (fun t => t.app K) h₂)

/-- The levels of a homotopy fibre of diagrams of Kan complexes are Kan complexes. -/
theorem kanComplex_fibre {A B : NUpleSimplicialSpace.{u} n} (φ : A ⟶ B)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K)) (p : B.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((fibre φ p).obj K) :=
  have : ∀ K, SSet.KanComplex ((point.{u} n).obj K) := fun _ => kanComplex_stdSimplex_zero
  kanComplex_hoPullbackFunctor φ _ K

/-- The degenerate images of an object map to those of its image. -/
theorem pointMap_comp {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (p : X.Obj) :
    pointMap X p ≫ f = pointMap Y (objMap f p) :=
  NatTrans.ext (funext fun K => (SSet.const_comp _ _).trans (congrArg SSet.const
    (congrArg (fun t => t.app (op ⦋0⦌) p) (f.naturality (toZero K.unop).op))))

/-- Maps of maps by weak equivalences link the homotopy fibres. -/
theorem levelwiseLink_fibre {A B A' B' : NUpleSimplicialSpace.{u} n} {φ : A ⟶ B} {φ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : φ ≫ b = a ≫ φ') (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kA' : ∀ K, SSet.KanComplex (A'.obj K))
    (kB' : ∀ K, SSet.KanComplex (B'.obj K)) (ha : ∀ K, IsWeakEquivalence (a.app K))
    (hb : ∀ K, IsWeakEquivalence (b.app K)) (p : B.Obj) :
    LevelwiseLink (fibre φ p) (fibre φ' (objMap b p)) := by
  refine ⟨kanComplex_fibre φ kA kB p, kanComplex_fibre φ' kA' kB' _,
    hoPullbackFunctor.map a (𝟙 _) b h ((pointMap_comp b p).trans (Category.id_comp _).symm),
    fun K => ?_⟩
  have := kA
  have := kB
  have := kA'
  have := kB'
  have : ∀ K, SSet.KanComplex ((point.{u} n).obj K) := fun _ => kanComplex_stdSimplex_zero
  exact isWeakEquivalence_hoPullbackFunctor_map_app h
    ((pointMap_comp b p).trans (Category.id_comp _).symm) K (ha K) (isWeakEquivalence_id _) (hb K)

/-- The constant paths. -/
noncomputable def pathsConst (X : NUpleSimplicialSpace.{u} n) : X ⟶ paths X where
  app K := pathSpace.const (X.obj K)
  naturality _ _ φ := (pathSpace.const_map (X.map φ)).symm

/-- The constant paths end where they are. -/
theorem pathsConst_comp_pathsEv (X : NUpleSimplicialSpace.{u} n) (i : Fin 2) :
    pathsConst X ≫ pathsEv X i = 𝟙 X :=
  NatTrans.ext (funext fun K => pathSpace.const_ev (X.obj K) i)

/-- Homotopy fibres over objects in one component are linked. -/
theorem eqvGen_fibre_of_π₀_eq {A B : NUpleSimplicialSpace.{u} n} (φ : A ⟶ B)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K)) {p p' : B.Obj}
    (h : SSet.π₀.mk p = SSet.π₀.mk p') :
    Relation.EqvGen LevelwiseLink (fibre φ p) (fibre φ p') := by
  obtain ⟨γ, γ₀, γ₁⟩ := exists_obj_paths B kB h
  have kP : ∀ K, SSet.KanComplex ((paths B).obj K) := fun K => by
    have := kB K
    exact kanComplex_pathSpace _
  have key : ∀ i, LevelwiseLink (fibre (φ ≫ pathsConst B) γ) (fibre φ (objMap (pathsEv B i) γ)) :=
    fun i => levelwiseLink_fibre (𝟙 A) (pathsEv B i)
      (by rw [Category.assoc, pathsConst_comp_pathsEv, Category.comp_id, Category.id_comp])
      kA kP kA kB (fun _ => isWeakEquivalence_id _)
      (fun _ => isWeakEquivalence_pathSpace_ev _ i) γ
  have h₀ := key 0
  have h₁ := key 1
  rw [show objMap (pathsEv B 0) γ = p from γ₀] at h₀
  rw [show objMap (pathsEv B 1) γ = p' from γ₁] at h₁
  exact .trans _ _ _ (.symm _ _ (.rel _ _ h₀)) (.rel _ _ h₁)

/-- Along a chain of links of maps of Kan diagrams both ends are such maps. -/
theorem kanComplex_iff_of_eqvGen_arrow {f g : Arrow (NUpleSimplicialSpace.{u} n)}
    (h : Relation.EqvGen ArrowLink f g) :
    ((∀ K, SSet.KanComplex (f.left.obj K)) ∧ ∀ K, SSet.KanComplex (f.right.obj K)) ↔
      (∀ K, SSet.KanComplex (g.left.obj K)) ∧ ∀ K, SSet.KanComplex (g.right.obj K) := by
  induction h with
  | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Along a chain of links of maps every homotopy fibre of one side is linked to one of the
other. -/
theorem exists_eqvGen_fibre {f g : Arrow (NUpleSimplicialSpace.{u} n)}
    (h : Relation.EqvGen ArrowLink f g)
    (kf : (∀ K, SSet.KanComplex (f.left.obj K)) ∧ ∀ K, SSet.KanComplex (f.right.obj K)) :
    (∀ p, ∃ q, Relation.EqvGen LevelwiseLink (fibre f.hom p) (fibre g.hom q)) ∧
      ∀ q, ∃ p, Relation.EqvGen LevelwiseLink (fibre f.hom p) (fibre g.hom q) := by
  induction h with
  | rel f g h =>
    obtain ⟨⟨kl, kr⟩, ⟨kl', kr'⟩, a, ha, hb⟩ := h
    have key := levelwiseLink_fibre a.left a.right a.w.symm kl kr kl' kr' ha hb
    refine ⟨fun p => ⟨_, .rel _ _ (key p)⟩, fun q => ?_⟩
    obtain ⟨p, hp⟩ := (hb (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk q)
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
    exact ⟨p, .trans _ _ _ (.rel _ _ (key p))
      (eqvGen_fibre_of_π₀_eq _ kl' kr' ((SSet.mapπ₀_mk _ _).symm.trans hp))⟩
  | refl f => exact ⟨fun p => ⟨p, .refl _⟩, fun p => ⟨p, .refl _⟩⟩
  | symm f g h ih =>
    have ih := ih ((kanComplex_iff_of_eqvGen_arrow h).2 kf)
    refine ⟨fun p => ?_, fun q => ?_⟩
    · obtain ⟨a, ha⟩ := ih.2 p
      exact ⟨a, .symm _ _ ha⟩
    · obtain ⟨a, ha⟩ := ih.1 q
      exact ⟨a, .symm _ _ ha⟩
  | trans f g k h h' ih ih' =>
    have ih := ih kf
    have ih' := ih' ((kanComplex_iff_of_eqvGen_arrow h).1 kf)
    refine ⟨fun p => ?_, fun q => ?_⟩
    · obtain ⟨a, ha⟩ := ih.1 p
      obtain ⟨b, hb⟩ := ih'.1 a
      exact ⟨b, .trans _ _ _ ha hb⟩
    · obtain ⟨a, ha⟩ := ih'.2 q
      obtain ⟨b, hb⟩ := ih.2 a
      exact ⟨b, .trans _ _ _ hb ha⟩

/-- The target of a pullback-hom map of diagrams of Kan complexes has Kan levels. -/
theorem kanComplex_pullbackHomTarget {A B : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ B)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((pullbackHomTarget φ).obj K) := by
  have : ∀ a K, SSet.KanComplex ((A.curry.obj a).obj K) := fun a K => kA _
  have : ∀ a K, SSet.KanComplex ((B.curry.obj a).obj K) := fun a K => kB _
  have : ∀ K, SSet.KanComplex ((A.curry.obj (op ⦋0⦌) ⊗ A.curry.obj (op ⦋0⦌)).obj K) := fun K =>
    kanComplex_tensor ((A.curry.obj (op ⦋0⦌)).obj K) ((A.curry.obj (op ⦋0⦌)).obj K)
  have : ∀ K, SSet.KanComplex ((B.curry.obj (op ⦋0⦌) ⊗ B.curry.obj (op ⦋0⦌)).obj K) := fun K =>
    kanComplex_tensor ((B.curry.obj (op ⦋0⦌)).obj K) ((B.curry.obj (op ⦋0⦌)).obj K)
  exact kanComplex_hoPullbackFunctor (endpoints B) _ K

/-- Weakly equivalent maps have weakly equivalent pullback-hom maps. -/
theorem arrowLink_pullbackHom {A B A' B' : NUpleSimplicialSpace.{u} (n + 1)} {φ : A ⟶ B}
    {φ' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B') (h : φ ≫ b = a ≫ φ')
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kA' : ∀ K, SSet.KanComplex (A'.obj K)) (kB' : ∀ K, SSet.KanComplex (B'.obj K))
    (ha : ∀ K, IsWeakEquivalence (a.app K)) (hb : ∀ K, IsWeakEquivalence (b.app K)) :
    ArrowLink (Arrow.mk (pullbackHom φ)) (Arrow.mk (pullbackHom φ')) := by
  have hcurry : ∀ c, (curryMap φ).app c ≫ (curryMap b).app c =
      (curryMap a).app c ≫ (curryMap φ').app c := fun c => NatTrans.ext (funext fun K =>
    congrArg (fun t => t.app (op ((consFunctor n).obj (c.unop, K.unop)))) h)
  let a₀ := (curryMap a).app (op ⦋0⦌)
  let b₀ := (curryMap b).app (op ⦋0⦌)
  have h₁ : endpoints B ≫ (b₀ ⊗ₘ b₀) = (curryMap b).app (op ⦋1⦌) ≫ endpoints B' :=
    (endpoints_naturality b).symm
  have h₂ : ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) ≫ (b₀ ⊗ₘ b₀) =
      (a₀ ⊗ₘ a₀) ≫ ((curryMap φ').app (op ⦋0⦌) ⊗ₘ (curryMap φ').app (op ⦋0⦌)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hcurry]
  refine ⟨⟨fun K => kA _, kanComplex_pullbackHomTarget φ kA kB⟩,
    ⟨fun K => kA' _, kanComplex_pullbackHomTarget φ' kA' kB'⟩,
    Arrow.homMk ((curryMap a).app (op ⦋1⦌))
      (hoPullbackFunctor.map ((curryMap b).app (op ⦋1⦌)) (a₀ ⊗ₘ a₀) (b₀ ⊗ₘ b₀) h₁ h₂) ?_,
    fun K => ha _, fun K => ?_⟩
  · exact (hoPullbackFunctor.lift_comp_map (endpoints_naturality φ) _ _ _ h₁ h₂
      ((curryMap a).app (op ⦋1⦌)) (endpoints_naturality φ') (hcurry _)
      (endpoints_naturality a).symm).symm
  · have kc : ∀ {Z : NUpleSimplicialSpace.{u} (n + 1)}, (∀ K, SSet.KanComplex (Z.obj K)) →
        ∀ c K, SSet.KanComplex ((Z.curry.obj c).obj K) := fun hZ c K => hZ _
    have kt : ∀ {Z : NUpleSimplicialSpace.{u} n}, (∀ K, SSet.KanComplex (Z.obj K)) →
        ∀ K, SSet.KanComplex ((Z ⊗ Z).obj K) := fun {Z} hZ K =>
      have := hZ K
      kanComplex_tensor (Z.obj K) (Z.obj K)
    have := kc kA (op ⦋0⦌)
    have := kc kB (op ⦋0⦌)
    have := kc kA' (op ⦋0⦌)
    have := kc kB' (op ⦋0⦌)
    have := kc kB (op ⦋1⦌)
    have := kc kB' (op ⦋1⦌)
    have := kt (kc kA (op ⦋0⦌))
    have := kt (kc kB (op ⦋0⦌))
    have := kt (kc kA' (op ⦋0⦌))
    have := kt (kc kB' (op ⦋0⦌))
    exact isWeakEquivalence_hoPullbackFunctor_map_app h₁ h₂ K (hb _)
      (isWeakEquivalence_tensorHom_of_kanComplex (ha _) (ha _))
      (isWeakEquivalence_tensorHom_of_kanComplex (hb _) (hb _))

/-- The space of arrows of a homotopy fibre is linked to a homotopy fibre of the pullback-hom
map. -/
theorem exists_eqvGen_homSpace_fibre {A B : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ B)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K)) (p : B.Obj)
    (x y : (fibre φ p).Obj) :
    ∃ e, Relation.EqvGen LevelwiseLink ((fibre φ p).homSpace x y) (fibre (pullbackHom φ) e) := by
  revert x y
  rw [fibre, ← Category.comp_id (pointMap B p)]
  intro x y
  have : ∀ K, SSet.KanComplex (A.obj K) := kA
  have : ∀ K, SSet.KanComplex (B.obj K) := kB
  have : ∀ K, SSet.KanComplex ((point.{u} (n + 1)).obj K) := fun _ => kanComplex_stdSimplex_zero
  let φ' : hoPullbackFunctor φ (𝟙 B) ⟶ B := hoPullbackFunctor.snd φ (𝟙 B)
  have kA' := kanComplex_hoPullbackFunctor φ (𝟙 B)
  let ι : hoPullbackFunctor φ (pointMap B p ≫ 𝟙 B) ⟶ hoPullbackFunctor φ (𝟙 B) :=
    hoPullbackFunctor.map (𝟙 A) (pointMap B p) (𝟙 B)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  have ht : toTerminal (hoPullbackFunctor φ (pointMap B p ≫ 𝟙 B)) = hoPullbackFunctor.snd _ _ :=
    point_hom_ext _ _
  have hi : ∀ K, IsHomotopyPullback (ι.app K) ((toTerminal _).app K) (φ'.app K)
      ((pointMap B p).app K) := fun K => by
    rw [ht]
    exact isHomotopyPullback_hoPullback_map_snd (φ.app K) (𝟙 (B.obj K)) ((pointMap B p).app K)
  obtain ⟨e', he'⟩ := exists_eqvGen_homSpace_of_isHomotopyPullback φ' kA' kB
    (kanComplex_hoPullbackFunctor _ _) ι p
    (NatTrans.ext (funext fun K => (hi K).w)) hi x y
  let a : A ⟶ hoPullbackFunctor φ (𝟙 B) := hoPullbackFunctor.lift (a := 𝟙 A) (b := φ)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have ha : ∀ K, IsWeakEquivalence (a.app K) := fun K => by
    have e : a ≫ hoPullbackFunctor.fst φ (𝟙 B) = 𝟙 A :=
      NatTrans.ext (funext fun K => hoPullback.lift_fst (congrArg (fun t => t.app K)
        ((Category.id_comp _).trans (Category.comp_id φ).symm)))
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _) ?_
    exact Eq.mpr (congrArg IsWeakEquivalence (congrArg (fun t => t.app K) e))
      (isWeakEquivalence_id _)
  have hl : φ ≫ 𝟙 B = a ≫ φ' := (Category.comp_id _).trans
    (NatTrans.ext (funext fun K => (hoPullback.lift_snd (congrArg (fun t => t.app K)
      ((Category.id_comp _).trans (Category.comp_id φ).symm))).symm))
  obtain ⟨e, he⟩ := (exists_eqvGen_fibre (.rel _ _ (arrowLink_pullbackHom a (𝟙 B) hl kA kB kA' kB
    ha fun _ => isWeakEquivalence_id _)) ⟨fun K => kA _, kanComplex_pullbackHomTarget φ kA kB⟩).2 e'
  exact ⟨e, .trans _ _ _ he' (.symm _ _ he)⟩

/-- Adjoints for the cells of the degrees up to `i` in the underlying n-fold Segal spaces of the
homotopy fibres follow, for a class of maps closed under pullback-hom maps up to weak
equivalence, from adjoints for the cells of degree one. -/
theorem admitsAdjointCells_underlyingSegal_fibre
    (C : ℕ → ∀ {N : ℕ} {A B : NUpleSimplicialSpace.{u} N}, (A ⟶ B) → Prop)
    (kan : ∀ {i N : ℕ} {A B : NUpleSimplicialSpace.{u} N} {φ : A ⟶ B}, C i φ →
      (∀ K, SSet.KanComplex (A.obj K)) ∧ ∀ K, SSet.KanComplex (B.obj K))
    (dim : ∀ {i N : ℕ} {A B : NUpleSimplicialSpace.{u} N} {φ : A ⟶ B}, C i φ → i < N)
    (step : ∀ {i N : ℕ} {A B : NUpleSimplicialSpace.{u} (N + 1)} {φ : A ⟶ B}, C (i + 1) φ → 0 < i →
      ∃ (A' B' : NUpleSimplicialSpace.{u} N) (φ' : A' ⟶ B'), C i φ' ∧
        Relation.EqvGen ArrowLink (Arrow.mk (pullbackHom φ)) (Arrow.mk φ'))
    (base : ∀ {i N : ℕ} {A B : NUpleSimplicialSpace.{u} N} {φ : A ⟶ B}, C i φ → 0 < i →
      ∀ p, AdmitsAdjointCells (((underlyingSegal N).obj (fibre φ p)).cells 1))
    {i N : ℕ} {A B : NUpleSimplicialSpace.{u} N} {φ : A ⟶ B} (hφ : C i φ) (p : B.Obj) {j : ℕ}
    (hj : 0 < j) (hji : j ≤ i) :
    AdmitsAdjointCells (((underlyingSegal N).obj (fibre φ p)).cells j) := by
  refine admitsAdjointCells_underlyingSegal
    (fun i {N} X => ∃ (A B : NUpleSimplicialSpace.{u} N) (φ : A ⟶ B) (p : B.Obj),
      C i φ ∧ Relation.EqvGen LevelwiseLink (fibre φ p) X)
    ?_ ?_ ?_ ?_ j ⟨A, B, φ, p, hφ, .refl _⟩ hj hji
  · rintro i N X ⟨A, B, φ, p, h, hX⟩
    exact (kanComplex_iff_of_eqvGen hX).1 (kanComplex_fibre φ (kan h).1 (kan h).2 p)
  · rintro i N X ⟨A, B, φ, p, h, -⟩
    exact dim h
  · rintro i N X ⟨A, B, φ, p, h, hX⟩ hi x y
    obtain ⟨x', y', hxy⟩ :=
      (exists_eqvGen_homSpace hX (kanComplex_fibre φ (kan h).1 (kan h).2 p)).2 x y
    obtain ⟨A', B', φ', hφ', hl⟩ := step h hi
    obtain ⟨e, he⟩ := exists_eqvGen_homSpace_fibre φ (kan h).1 (kan h).2 p x' y'
    obtain ⟨e', he'⟩ := (exists_eqvGen_fibre hl
      ⟨fun K => (kan h).1 _, kanComplex_pullbackHomTarget φ (kan h).1 (kan h).2⟩).1 e
    exact ⟨A', B', φ', e', hφ',
      .trans _ _ _ (.symm _ _ (.trans _ _ _ he he')) hxy⟩
  · rintro i N X ⟨A, B, φ, p, h, hX⟩ hi
    exact (admitsAdjointCells_underlyingSegal_iff_of_eqvGen 1 hX).1 (base h hi p)

end HigherCat.Bridge
