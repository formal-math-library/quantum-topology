import Canon.AlgebraicTopology.Orbispace.Basic
import Canon.AlgebraicTopology.Orbispace.Basic.InternalHom

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Orbispace.Basic

open Classical

/-- The simplicial category of Kan complexes. -/
abbrev Kan : Type (u + 1) := ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y

/-- The simplicial thickening of `[n]`. -/
abbrev Th (n : ℕ) : Type u := SimplicialThickening (ULift.{u} (Fin (n + 1)))

/-- The point `Δ[0]` as a Kan complex. -/
def ptKan : Kan.{u} := ⟨Δ[0], by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance⟩

/-- An internal hom into a terminal simplicial set is terminal. -/
def isTerminalIhom {T : SSet.{u}} (hT : IsTerminal T) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj T) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hT.from _)) fun _ _ => uncurry_injective (hT.hom_ext _ _)

variable {n : ℕ}

/-- The hom object of the thickening from `i` to `j` is empty unless `i ≤ j`. -/
def emptyHom {i j : Th.{u} n} (h : ¬ i.as ≤ j.as) (X : SSet.{u}) : (i ⟶[SSet.{u}] j) ⟶ X where
  app _ := ↾fun x => (h (SimplicialThickening.Path.le
    ((x : ComposableArrows (i ⟶ j) _).obj 0))).elim
  naturality _ _ _ := by
    ext x
    exact (h (SimplicialThickening.Path.le ((x : ComposableArrows (i ⟶ j) _).obj 0))).elim

lemma hom_ext_of_not_le {i j : Th.{u} n} (h : ¬ i.as ≤ j.as) {Z X : SSet.{u}}
    (f g : (i ⟶[SSet.{u}] j) ⊗ Z ⟶ X) : f = g := by
  ext k x
  exact (h (SimplicialThickening.Path.le ((x.1 : ComposableArrows (i ⟶ j) _).obj 0))).elim

lemma hom_ext_of_not_le' {i j : Th.{u} n} (h : ¬ i.as ≤ j.as) {Z X : SSet.{u}}
    (f g : Z ⊗ (i ⟶[SSet.{u}] j) ⟶ X) : f = g := by
  ext k x
  exact (h (SimplicialThickening.Path.le ((x.2 : ComposableArrows (i ⟶ j) _).obj 0))).elim

lemma eId_eqToHom {a b : Kan.{u}} (e : a = b) :
    eId SSet.{u} a ≫ eqToHom (by rw [e]) = eId SSet.{u} b := by
  subst e; simp

lemma eqToHom_tensor_eComp {a a' b b' c c' : Kan.{u}} (ea : a = a') (eb : b = b')
    (ec : c = c') :
    (eqToHom (by rw [ea, eb]) ⊗ₘ eqToHom (by rw [eb, ec])) ≫ eComp SSet.{u} a' b' c' =
      eComp SSet.{u} a b c ≫ eqToHom (by rw [ea, ec]) := by
  subst ea eb ec; simp

section Cone

variable (F : kanComplexNerve.{u} _⦋n⦌) (Q : ULift.{u} (Fin (n + 1)) → Prop)
  (hQ : ∀ a b, a ≤ b → Q a → Q b)

/-- The objects of the simplex `F` with the vertices in `Q` replaced by the point. -/
def coneObj (i : Th.{u} n) : Kan.{u} := if Q i.as then ptKan else F.obj i

variable {F Q}

lemma coneObj_pos {i : Th.{u} n} (h : Q i.as) : coneObj F Q i = ptKan := if_pos h

lemma coneObj_neg {i : Th.{u} n} (h : ¬ Q i.as) : coneObj F Q i = F.obj i := if_neg h

/-- A hom object into a vertex replaced by the point is terminal. -/
def isTerminalConeHom {j : Th.{u} n} (h : Q j.as) (a : Kan.{u}) :
    IsTerminal (a ⟶[SSet.{u}] coneObj F Q j) :=
  isTerminalIhom (IsTerminal.ofIso stdSimplex.isTerminalObj₀
    (eqToIso (congrArg (fun x : Kan.{u} => x.obj) (coneObj_pos h)).symm)) _

variable (F Q)

/-- The hom components of the cone simplex. -/
def coneMap (i j : Th.{u} n) : (i ⟶[SSet.{u}] j) ⟶ (coneObj F Q i ⟶[SSet.{u}] coneObj F Q j) :=
  if hj : Q j.as then (isTerminalConeHom hj _).from _
  else if hij : i.as ≤ j.as then F.map i j ≫ eqToHom (by
    rw [coneObj_neg (fun hi => hj (hQ _ _ hij hi)), coneObj_neg hj])
  else emptyHom hij _

/-- The simplex `F` of `S` with the vertices in the upward closed set `Q` sent to the point. -/
def coneSimplex : kanComplexNerve.{u} _⦋n⦌ where
  obj := coneObj F Q
  map := coneMap F Q hQ
  map_id i := by
    by_cases hi : Q i.as
    · exact (isTerminalConeHom hi _).hom_ext _ _
    · rw [coneMap, dif_neg hi, dif_pos le_rfl, F.map_id_assoc]
      exact eId_eqToHom (coneObj_neg hi).symm
  map_comp i j k := by
    by_cases hk : Q k.as
    · exact (isTerminalConeHom hk _).hom_ext _ _
    by_cases hij : i.as ≤ j.as
    swap
    · exact hom_ext_of_not_le hij _ _
    by_cases hjk : j.as ≤ k.as
    swap
    · exact hom_ext_of_not_le' hjk _ _
    have hj : ¬ Q j.as := fun h => hk (hQ _ _ hjk h)
    have hi : ¬ Q i.as := fun h => hj (hQ _ _ hij h)
    rw [coneMap, dif_neg hk, dif_pos (hij.trans hjk), coneMap, dif_neg hj, dif_pos hij,
      coneMap, dif_neg hk, dif_pos hjk, F.map_comp_assoc, ← tensorHom_comp_tensorHom,
      Category.assoc, eqToHom_tensor_eComp (coneObj_neg hi).symm (coneObj_neg hj).symm
        (coneObj_neg hk).symm]

end Cone

lemma hom_ext_of_not_le'' {i j : Th.{u} n} (h : ¬ i.as ≤ j.as) {X : SSet.{u}}
    (f g : (i ⟶[SSet.{u}] j) ⟶ X) : f = g := by
  ext k x
  exact (h (SimplicialThickening.Path.le ((x : ComposableArrows (i ⟶ j) _).obj 0))).elim

lemma map_eq_comp {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (E : kanComplexNerve.{u} _⦋n⦌) :
    kanComplexNerve.{u}.map θ.op E =
      (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{u} E := rfl

lemma comp_comp_eqToHom {W X Y Z Z' : SSet.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h1 : Y = Z)
    (h2 : Z = Z') (h3 : Y = Z') : (f ≫ g ≫ eqToHom h1) ≫ eqToHom h2 = (f ≫ g) ≫ eqToHom h3 := by
  subst h1 h2; simp

lemma coneSimplex_map {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (F : kanComplexNerve.{u} _⦋n⦌)
    (Q : ULift.{u} (Fin (n + 1)) → Prop) (hQ : ∀ a b, a ≤ b → Q a → Q b) :
    kanComplexNerve.{u}.map θ.op (coneSimplex F Q hQ) =
      coneSimplex (kanComplexNerve.{u}.map θ.op F) (fun a => Q (θ.toOrderHom.uliftMap a))
        (fun _ _ hab h => hQ _ _ (θ.toOrderHom.uliftMap.monotone hab) h) := by
  rw [map_eq_comp, map_eq_comp]
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  by_cases hj : Q (θ.toOrderHom.uliftMap j.as)
  · exact (isTerminalConeHom (F := kanComplexNerve.{u}.map θ.op F) hj _).hom_ext _ _
  by_cases hij : i.as ≤ j.as
  swap
  · exact hom_ext_of_not_le'' hij _ _
  change ((SimplicialThickening.functor _).map i j ≫ coneMap F Q hQ _ _) ≫ _ =
    coneMap _ _ (fun _ _ hab h => hQ _ _ (θ.toOrderHom.uliftMap.monotone hab) h) i j
  unfold coneMap
  have hj' : ¬ Q ((SimplicialThickening.functor θ.toOrderHom.uliftMap).obj j).as := hj
  have hij' : ((SimplicialThickening.functor θ.toOrderHom.uliftMap).obj i).as ≤
      ((SimplicialThickening.functor θ.toOrderHom.uliftMap).obj j).as :=
    θ.toOrderHom.uliftMap.monotone hij
  simp only [dif_neg hj, dif_neg hj', dif_pos hij, dif_pos hij']
  exact comp_comp_eqToHom _ _ _ _ _

lemma comp_eqToHom_eqToHom {X Y Z : SSet.{u}} (f : X ⟶ Y) (h1 : Y = Z) (h2 : Z = Y) :
    (f ≫ eqToHom h1) ≫ eqToHom h2 = f := by
  subst h1; simp

lemma coneSimplex_of_forall_not (F : kanComplexNerve.{u} _⦋n⦌)
    (Q : ULift.{u} (Fin (n + 1)) → Prop) (hQ : ∀ a b, a ≤ b → Q a → Q b) (h : ∀ a, ¬ Q a) :
    coneSimplex F Q hQ = F := by
  refine EnrichedFunctor.ext _ (fun i => coneObj_neg (h _)) fun i j => ?_
  by_cases hij : i.as ≤ j.as
  swap
  · exact hom_ext_of_not_le'' hij _ _
  change coneMap F Q hQ _ _ ≫ _ = _
  rw [coneMap, dif_neg (h _), dif_pos hij]
  exact comp_eqToHom_eqToHom _ _ _

/-- Two simplices of `S` all of whose objects are the point are equal. -/
lemma eq_of_obj_eq_pt (E E' : kanComplexNerve.{u} _⦋n⦌) (h : ∀ i, E.obj i = ptKan)
    (h' : ∀ i, E'.obj i = ptKan) : E = E' := by
  refine EnrichedFunctor.ext _ (fun i => (h i).trans (h' i).symm) fun i j => ?_
  refine (isTerminalIhom (IsTerminal.ofIso stdSimplex.isTerminalObj₀ (eqToIso
    (congrArg (fun x : Kan.{u} => x.obj) (h' j)).symm)) _).hom_ext _ _

lemma coneSimplex_congr {F F' : kanComplexNerve.{u} _⦋n⦌} (hF : F = F')
    {Q Q' : ULift.{u} (Fin (n + 1)) → Prop} (hQQ : Q = Q') (hQ : ∀ a b, a ≤ b → Q a → Q b)
    (hQ' : ∀ a b, a ≤ b → Q' a → Q' b) : coneSimplex F Q hQ = coneSimplex F' Q' hQ' := by
  subst hF hQQ; rfl

/-- The simplices of `coneExt`. -/
def coneExtApp {X : SSet.{u + 1}} {N : ℕ} (p : X ⟶ Δ[N]) (k₀ : Fin (N + 1))
    (G : X ⟶ kanComplexNerve.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    kanComplexNerve.{u}.obj k :=
  coneSimplex (n := k.unop.len) (G.app k x)
    (fun a => k₀ ≤ stdSimplex.asOrderHom (p.app k x) a.down)
    (fun _ _ hab h => h.trans ((stdSimplex.asOrderHom (p.app k x)).monotone hab))

/-- The map `X ⟶ S` that agrees with `G` and sends the simplices over `p ≥ k₀` to the point. -/
def coneExt {X : SSet.{u + 1}} {N : ℕ} (p : X ⟶ Δ[N]) (k₀ : Fin (N + 1))
    (G : X ⟶ kanComplexNerve.{u}) : X ⟶ kanComplexNerve.{u} where
  app k := TypeCat.ofHom (coneExtApp p k₀ G k)
  naturality k k' θ := by
    ext x
    change coneSimplex _ _ _ = kanComplexNerve.{u}.map θ.unop.op (coneSimplex _ _ _)
    rw [coneSimplex_map]
    refine coneSimplex_congr (NatTrans.naturality_apply G θ x) ?_ _ _
    have hp := NatTrans.naturality_apply p θ x
    erw [hp]
    rfl

/-- A map into `S` all of whose simplices have only the point as objects. -/
def IsPt {X : SSet.{u + 1}} (h : X ⟶ kanComplexNerve.{u}) : Prop :=
  ∀ k x i, ((h.app k x : kanComplexNerve.{u}.obj k) :
    EnrichedFunctor SSet.{u} (Th.{u} k.unop.len) Kan.{u}).obj i = ptKan

lemma IsPt.ext {X : SSet.{u + 1}} {h h' : X ⟶ kanComplexNerve.{u}} (hh : IsPt h)
    (hh' : IsPt h') : h = h' := by
  ext k x
  exact eq_of_obj_eq_pt (n := k.unop.len) _ _ (hh k x) (hh' k x)

lemma IsPt.comp {X Y : SSet.{u + 1}} (f : X ⟶ Y) {h : Y ⟶ kanComplexNerve.{u}} (hh : IsPt h) :
    IsPt (f ≫ h) := fun k x i => hh k (f.app k x) i

/-- The point of `S`. -/
def ptVertex : kanComplexNerve.{u} _⦋0⦌ := kanComplexNerve.vertexOf ptKan

lemma isPt_const (X : SSet.{u + 1}) : IsPt (const ptVertex.{u} : X ⟶ _) := fun _ _ _ => rfl

lemma comp_coneExt {X Y : SSet.{u + 1}} {N : ℕ} (f : Y ⟶ X) (p : X ⟶ Δ[N]) (k₀ : Fin (N + 1))
    (G : X ⟶ kanComplexNerve.{u}) : f ≫ coneExt p k₀ G = coneExt (f ≫ p) k₀ (f ≫ G) := by
  ext k x
  rfl

lemma coneExt_congr {X : SSet.{u + 1}} {N N' : ℕ} {p : X ⟶ Δ[N]} {p' : X ⟶ Δ[N']}
    {k₀ : Fin (N + 1)} {k₀' : Fin (N' + 1)} {G G' : X ⟶ kanComplexNerve.{u}}
    (hp : ∀ k x a, k₀ ≤ stdSimplex.asOrderHom (p.app k x) a ↔
      k₀' ≤ stdSimplex.asOrderHom (p'.app k x) a) (hG : G = G') :
    coneExt p k₀ G = coneExt p' k₀' G' := by
  subst hG
  ext k x
  exact coneSimplex_congr rfl (funext fun a => propext (hp k x a.down)) _ _

lemma coneExt_of_forall_not {X : SSet.{u + 1}} {N : ℕ} (p : X ⟶ Δ[N]) (k₀ : Fin (N + 1))
    (G : X ⟶ kanComplexNerve.{u}) (h : ∀ k x a, ¬ k₀ ≤ stdSimplex.asOrderHom (p.app k x) a) :
    coneExt p k₀ G = G := by
  ext k x
  exact coneSimplex_of_forall_not (n := k.unop.len) _ _ _ fun a => h k x a.down

lemma isPt_coneExt_of_forall {X : SSet.{u + 1}} {N : ℕ} (p : X ⟶ Δ[N]) (k₀ : Fin (N + 1))
    (G : X ⟶ kanComplexNerve.{u}) (h : ∀ k x a, k₀ ≤ stdSimplex.asOrderHom (p.app k x) a) :
    IsPt (coneExt p k₀ G) := fun k x i =>
  coneObj_pos (n := k.unop.len) (F := G.app k x)
    (Q := fun a => k₀ ≤ stdSimplex.asOrderHom (p.app k x) a.down) (h k x i.as.down)

lemma isPt_coneExt {X : SSet.{u + 1}} {N : ℕ} (p : X ⟶ Δ[N]) (k₀ : Fin (N + 1))
    {G : X ⟶ kanComplexNerve.{u}} (hG : IsPt G) : IsPt (coneExt p k₀ G) := fun k x i => by
  by_cases hi : k₀ ≤ stdSimplex.asOrderHom (p.app k x) i.as.down
  · exact coneObj_pos (n := k.unop.len) (F := G.app k x)
      (Q := fun a => k₀ ≤ stdSimplex.asOrderHom (p.app k x) a.down) hi
  · exact (coneObj_neg (n := k.unop.len) (F := G.app k x)
      (Q := fun a => k₀ ≤ stdSimplex.asOrderHom (p.app k x) a.down) hi).trans (hG k x i)

lemma asOrderHom_comp_map {X : SSet.{u + 1}} {N N' : ℕ} (p : X ⟶ Δ[N]) (θ : ⦋N⦌ ⟶ ⦋N'⦌)
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) (a : Fin (k.unop.len + 1)) :
    stdSimplex.asOrderHom ((p ≫ SSet.stdSimplex.map θ).app k x) a =
      θ.toOrderHom (stdSimplex.asOrderHom (p.app k x) a) := rfl

lemma whisker_smap {B Z : SSet.{u + 1}} {a b d : SimplexCategory} (f : a ⟶ b) (g : b ⟶ d)
    (h : a ⟶ d) (hfg : f ≫ g = h) (G : B ⊗ SSet.stdSimplex.obj d ⟶ Z) :
    (B ◁ SSet.stdSimplex.map f) ≫ (B ◁ SSet.stdSimplex.map g) ≫ G =
      (B ◁ SSet.stdSimplex.map h) ≫ G := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← hfg, (SSet.stdSimplex.map_comp f g).symm]

lemma whisker_smap_id {B Z : SSet.{u + 1}} {a b : SimplexCategory} (f : a ⟶ b) (g : b ⟶ a)
    (hfg : f ≫ g = 𝟙 a) (G : B ⊗ SSet.stdSimplex.obj a ⟶ Z) :
    (B ◁ SSet.stdSimplex.map f) ≫ (B ◁ SSet.stdSimplex.map g) ≫ G = G := by
  rw [whisker_smap f g _ hfg, CategoryTheory.Functor.map_id SSet.stdSimplex a, whiskerLeft_id,
    Category.id_comp]

/-- `Q` represents `Y ↦ (B ⊗ Y ⟶ S)`, naturally in `Y`. -/
structure Rep (Q B : SSet.{u + 1}) where
  /-- The bijection. -/
  e (Y : SSet.{u + 1}) : (Y ⟶ Q) ≃ (B ⊗ Y ⟶ kanComplexNerve.{u})
  nat {Y Y' : SSet.{u + 1}} (f : Y' ⟶ Y) (q : Y ⟶ Q) : e Y' (f ≫ q) = (B ◁ f) ≫ e Y q

namespace Rep

variable {Q B : SSet.{u + 1}} (R : Rep.{u} Q B)

/-- The simplex of `Q` named by a map `B ⊗ Δ[m] ⟶ S`. -/
def smk {m : ℕ} (h : B ⊗ Δ[m] ⟶ kanComplexNerve.{u}) : Q _⦋m⦌ := yonedaEquiv ((R.e _).symm h)

/-- The map `B ⊗ Δ[m] ⟶ S` named by a simplex of `Q`. -/
def g {m : ℕ} (q : Q _⦋m⦌) : B ⊗ Δ[m] ⟶ kanComplexNerve.{u} := R.e _ (yonedaEquiv.symm q)

lemma g_smk {m : ℕ} (h : B ⊗ Δ[m] ⟶ kanComplexNerve.{u}) : R.g (R.smk h) = h := by
  simp [g, smk]

lemma smk_g {m : ℕ} (q : Q _⦋m⦌) : R.smk (R.g q) = q := by
  simp [g, smk]

lemma map_smk {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (h : B ⊗ Δ[m] ⟶ kanComplexNerve.{u}) :
    Q.map θ.op (R.smk h) = R.smk ((B ◁ SSet.stdSimplex.map θ) ≫ h) := by
  rw [smk, yonedaEquiv_naturality, smk]
  congr 1
  apply (R.e _).injective
  rw [R.nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma g_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (q : Q _⦋m⦌) :
    R.g (Q.map θ.op q) = (B ◁ SSet.stdSimplex.map θ) ≫ R.g q := by
  conv_lhs => rw [← R.smk_g q, map_smk, g_smk]

/-- The vertex of `Q` at the point: the constant map `B ⟶ S` at `Δ[0]`. -/
def c : Q _⦋0⦌ := R.smk (const ptVertex)

lemma isPt_g_c : IsPt (R.g R.c) := by
  rw [c, g_smk]
  exact isPt_const _

/-- The edge `x ⟶ c` that sends the cone point to `Δ[0]`. -/
def tEdge (x : Q _⦋0⦌) : Edge x R.c :=
  Edge.mk (R.smk (coneExt (snd B Δ[1]) 1 ((B ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫ R.g x)))
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd, coneExt_of_forall_not,
        whisker_smap_id _ _ (by ext i : 3; fin_cases i; rfl), smk_g]
      intro k x a
      rw [asOrderHom_comp_map]
      generalize stdSimplex.asOrderHom (_ : Δ[0] _⦋_⦌) a = t
      revert t
      decide)
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd, c]
      congr 1
      refine IsPt.ext (isPt_coneExt_of_forall _ _ _ fun k x a => ?_) (isPt_const _)
      rw [asOrderHom_comp_map]
      generalize stdSimplex.asOrderHom (_ : Δ[0] _⦋_⦌) a = t
      revert t
      decide)

/-- The edge `x ⟶ c` read off an edge `f : x ⟶ y`. -/
def uEdge {x y : Q _⦋0⦌} (f : Edge x y) : Edge x R.c :=
  Edge.mk (R.smk (coneExt (snd B Δ[1]) 1 (R.g f.edge)))
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd, coneExt_of_forall_not,
        ← g_map, ← SimplicialObject.δ, f.src_eq, smk_g]
      intro k x a
      rw [asOrderHom_comp_map]
      generalize stdSimplex.asOrderHom (_ : Δ[0] _⦋_⦌) a = t
      revert t
      decide)
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd, c]
      congr 1
      refine IsPt.ext (isPt_coneExt_of_forall _ _ _ fun k x a => ?_) (isPt_const _)
      rw [asOrderHom_comp_map]
      generalize stdSimplex.asOrderHom (_ : Δ[0] _⦋_⦌) a = t
      revert t
      decide)

/-- The triangle `f`, `tEdge y`, `uEdge f`. -/
def compT {x y : Q _⦋0⦌} (f : Edge x y) : Edge.CompStruct f (R.tEdge y) (R.uEdge f) :=
  Edge.CompStruct.mk (R.smk (coneExt (snd B Δ[2]) 2
      ((B ◁ SSet.stdSimplex.map (SimplexCategory.σ 1)) ≫ R.g f.edge)))
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd, coneExt_of_forall_not,
        whisker_smap_id _ _ (by ext i : 3; fin_cases i <;> rfl), smk_g]
      intro k x a
      rw [asOrderHom_comp_map]
      generalize stdSimplex.asOrderHom (_ : Δ[1] _⦋_⦌) a = t
      revert t
      decide)
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd]
      change _ = R.smk _
      congr 1
      refine coneExt_congr (fun k x a => ?_) ?_
      · rw [asOrderHom_comp_map]
        generalize stdSimplex.asOrderHom (_ : Δ[1] _⦋_⦌) a = t
        revert t
        decide
      · have hy : R.g y = (B ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ R.g f.edge :=
          (congrArg R.g f.tgt_eq).symm.trans (R.g_map (SimplexCategory.δ 0) f.edge)
        rw [hy, whisker_smap _ _ _ rfl, whisker_smap _ _ _ rfl]
        congr 3
        ext i : 3; fin_cases i <;> rfl)
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd]
      change _ = R.smk _
      congr 1
      refine coneExt_congr (fun k x a => ?_) ?_
      · rw [asOrderHom_comp_map]
        generalize stdSimplex.asOrderHom (_ : Δ[1] _⦋_⦌) a = t
        revert t
        decide
      · exact whisker_smap_id _ _ (by ext i : 3; fin_cases i <;> rfl) _)

/-- The triangle `tEdge x`, `id c`, `uEdge f`. -/
def compU {x y : Q _⦋0⦌} (f : Edge x y) : Edge.CompStruct (R.tEdge x) (.id R.c) (R.uEdge f) :=
  Edge.CompStruct.mk (R.smk (coneExt (snd B Δ[2]) 1
      ((B ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫ R.g f.edge)))
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd]
      change _ = R.smk _
      congr 1
      refine coneExt_congr (fun k x a => ?_) ?_
      · rw [asOrderHom_comp_map]
        generalize stdSimplex.asOrderHom (_ : Δ[1] _⦋_⦌) a = t
        revert t
        decide
      · have hx : R.g x = (B ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ R.g f.edge :=
          (congrArg R.g f.src_eq).symm.trans (R.g_map (SimplexCategory.δ 1) f.edge)
        rw [hx, whisker_smap _ _ _ rfl, whisker_smap _ _ _ rfl]
        congr 3
        ext i : 3; fin_cases i <;> rfl)
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd, Edge.id_edge,
        SimplicialObject.σ, c, map_smk]
      congr 1
      refine IsPt.ext (isPt_coneExt_of_forall _ _ _ fun k x a => ?_) ((isPt_const _).comp _)
      rw [asOrderHom_comp_map]
      generalize stdSimplex.asOrderHom (_ : Δ[1] _⦋_⦌) a = t
      revert t
      decide)
    (by
      rw [SimplicialObject.δ, map_smk, comp_coneExt, whiskerLeft_snd]
      change _ = R.smk _
      congr 1
      refine coneExt_congr (fun k x a => ?_) ?_
      · rw [asOrderHom_comp_map]
        generalize stdSimplex.asOrderHom (_ : Δ[1] _⦋_⦌) a = t
        revert t
        decide
      · exact whisker_smap_id _ _ (by ext i : 3; fin_cases i <;> rfl) _)

lemma tEdge_c : R.tEdge R.c = .id R.c := by
  apply Edge.ext
  rw [Edge.id_edge, SimplicialObject.σ]
  conv_rhs => rw [c, map_smk]
  change R.smk _ = R.smk _
  congr 1
  exact IsPt.ext (isPt_coneExt _ _ ((isPt_g_c R).comp _)) ((isPt_const _).comp _)

/-- The natural transformation `𝟭 ⟶ const c` of `hQ` given by the edges `tEdge`. -/
def η : 𝟭 (hoFunctor.obj Q) ⟶ (Functor.const _).obj (hoObj R.c) :=
  Truncated.HomotopyCategory.mkNatTrans
    (fun x => Truncated.HomotopyCategory.homMk (R.tEdge x).toTruncated) (fun x y e => by
      have h1 := Truncated.HomotopyCategory.homMk_comp_homMk
        (R.compT (Edge.ofTruncated e)).toTruncated
      have h2 := Truncated.HomotopyCategory.homMk_comp_homMk
        (R.compU (Edge.ofTruncated e)).toTruncated
      rw [Edge.toTruncated_id] at h2
      erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at h2
      exact h1.trans (h2.symm.trans (Category.comp_id _).symm))

lemma hom_eq_η {y : hoFunctor.obj Q} (φ : y ⟶ hoObj R.c) : φ = R.η.app y := by
  have h := R.η.naturality φ
  have hc : R.η.app (hoObj R.c) = 𝟙 _ := by
    change Truncated.HomotopyCategory.homMk (R.tEdge R.c).toTruncated = _
    rw [tEdge_c, Edge.toTruncated_id]
    erw [Truncated.HomotopyCategory.homMk_id]
    rfl
  rw [hc] at h
  simpa using h

lemma eq_c_of_isPt (v : Q _⦋0⦌) (h : IsPt (R.g v)) : v = R.c := by
  rw [← R.smk_g v, c]
  congr 1
  exact IsPt.ext h (isPt_const _)

end Rep

/-- `Fun(K, Q)` represents `Y ↦ ((B ⊗ K) ⊗ Y ⟶ S)` when `Q` represents `B ⊗ - ⟶ S`. -/
def ihomRep {Q B : SSet.{u + 1}} (K : SSet.{u + 1}) (R : Rep.{u} Q B) :
    Rep.{u} ((ihom K).obj Q) (B ⊗ K) where
  e Y :=
    { toFun := fun q => (α_ B K Y).hom ≫ R.e _ (uncurry q)
      invFun := fun h => curry ((R.e _).symm ((α_ B K Y).inv ≫ h))
      left_inv := fun q => by simp
      right_inv := fun h => by simp }
  nat f q := by
    simp only [Equiv.coe_fn_mk]
    rw [uncurry_natural_left, R.nat, ← associator_naturality_right_assoc]

/-- `OS = Fun(Tᵒᵖ, S)` represents `Y ↦ (Tᵒᵖ ⊗ Y ⟶ S)`. -/
def osRep : Rep.{u} orbispaces.{u} (finiteAbelianClassifyingSpaces.{u} : SSet).op where
  e _ :=
    { toFun := fun q => uncurry q
      invFun := fun h => curry h
      left_inv := fun q => curry_uncurry q
      right_inv := fun h => uncurry_curry h }
  nat f q := uncurry_natural_left f q

/-- The terminal orbispace `*`: the constant functor `Tᵒᵖ ⟶ S` at the point `Δ[0]`. -/
def pointOrbispace : Orbispace.{u} := osRep.c

lemma constDiagram_pt_eq (K : SSet.{u + 1}) :
    (curry (snd K orbispaces.{u})).app _ pointOrbispace.{u} = (ihomRep K osRep).c := by
  apply Rep.eq_c_of_isPt
  change IsPt ((α_ _ K _).hom ≫ uncurry (uncurry (yonedaEquiv.symm
    ((curry (snd K orbispaces.{u})).app _ pointOrbispace.{u}))))
  rw [← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
    uncurry_natural_left]
  exact ((osRep.isPt_g_c).comp _).comp _

/-- A cone over a pair whose second leg is an isomorphism and into whose first vertex
all parallel maps agree is a limit. -/
def isLimitOfSubsingleton {C : Type*} [Category C] {D : Discrete WalkingPair ⥤ C} (c : Cone D)
    (hsub : ∀ (W : C) (φ ψ : W ⟶ D.obj ⟨.left⟩), φ = ψ) [IsIso (c.π.app ⟨.right⟩)] :
    IsLimit c where
  lift s := s.π.app ⟨.right⟩ ≫ inv (c.π.app ⟨.right⟩)
  fac s j := by
    rcases j with ⟨⟨⟩⟩
    · exact hsub _ _ _
    · simp
  uniq s m hm := by
    rw [← hm ⟨.right⟩]
    simp

/-- All parallel maps into the image of `*` in `h(OS^K)` agree. -/
lemma hom_ext_pt (K : SSet.{u + 1}) {W : hoFunctor.obj ((ihom K).obj orbispaces.{u})}
    (φ ψ : W ⟶ (hoFunctor.map (curry (snd K orbispaces.{u}))).toFunctor.obj
      (hoObj pointOrbispace.{u})) : φ = ψ := by
  have e : (hoFunctor.map (curry (snd K orbispaces.{u}))).toFunctor.obj
      (hoObj pointOrbispace.{u}) = hoObj (ihomRep K osRep).c := by
    change hoObj ((curry (snd K orbispaces.{u})).app _ pointOrbispace.{u}) = _
    rw [constDiagram_pt_eq]
  have h := ((ihomRep K osRep).hom_eq_η (φ ≫ eqToHom e)).trans
    ((ihomRep K osRep).hom_eq_η (ψ ≫ eqToHom e)).symm
  exact (cancel_mono _).1 h

/-- All parallel maps into `*` in `h(OS)` agree. -/
lemma hom_ext_pt₀ {W : hoFunctor.obj orbispaces.{u}} (φ ψ : W ⟶ hoObj pointOrbispace.{u}) :
    φ = ψ :=
  (osRep.hom_eq_η φ).trans (osRep.hom_eq_η ψ).symm

/-- The map `Z ⟶ *` in `h(OS)`. -/
def toPt (Z : Orbispace.{u}) : hoObj Z ⟶ hoObj pointOrbispace.{u} :=
  Truncated.HomotopyCategory.homMk (osRep.tEdge Z).toTruncated

/-- The product `* × X = X` in `h(OS)`. -/
def ptFan (X : Orbispace.{u}) : BinaryFan (hoObj pointOrbispace.{u}) (hoObj X) :=
  BinaryFan.mk (toPt X) (𝟙 _)

/-- The second leg of a product cone `* × Z` is invertible. -/
lemma isIso_snd_of_isProductCone {Z : Orbispace.{u}}
    (c : BinaryFan (hoObj pointOrbispace.{u}) (hoObj Z)) (hc : IsProductCone c) :
    IsIso c.snd := by
  obtain ⟨hl⟩ := hc (𝟙_ SSet)
  let c₀ : orbispaces.{u} ⟶ (ihom (𝟙_ SSet)).obj orbispaces.{u} := curry (snd _ _)
  let r : (ihom (𝟙_ SSet.{u + 1})).obj orbispaces.{u} ⟶ orbispaces.{u} :=
    (λ_ _).inv ≫ (ihom.ev _).app _
  have hcr : c₀ ≫ r = 𝟙 _ := by
    simp only [c₀, r, ← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  let F := (hoFunctor.map c₀).toFunctor
  let G := (hoFunctor.map r).toFunctor
  have hFG : F ⋙ G = 𝟭 _ := by
    have e : hoFunctor.map c₀ ≫ hoFunctor.map r = 𝟙 _ := by
      rw [← Functor.map_comp, hcr, CategoryTheory.Functor.map_id]
    exact congrArg Cat.Hom.toFunctor e
  have e : F.obj (hoObj pointOrbispace.{u}) = hoObj (ihomRep (𝟙_ SSet) osRep).c := by
    change hoObj (c₀.app _ pointOrbispace.{u}) = _
    rw [constDiagram_pt_eq]
  let u : F.obj (hoObj Z) ⟶ F.obj (hoObj pointOrbispace.{u}) :=
    Truncated.HomotopyCategory.homMk ((ihomRep (𝟙_ SSet) osRep).tEdge (c₀.app _ Z)).toTruncated ≫
      eqToHom e.symm
  let d : Cone (pair (hoObj pointOrbispace.{u}) (hoObj Z) ⋙ F) :=
    { pt := F.obj (hoObj Z)
      π := Discrete.natTrans fun j => by
        rcases j with ⟨⟨⟩⟩
        exacts [u, 𝟙 _] }
  have hr : hl.lift d ≫ F.map c.snd = 𝟙 _ := hl.fac d ⟨.right⟩
  have hl2 : F.map c.snd ≫ hl.lift d = 𝟙 _ := by
    refine hl.hom_ext fun j => ?_
    rcases j with ⟨⟨⟩⟩
    · exact hom_ext_pt _ _ _
    · change (F.map c.snd ≫ hl.lift d) ≫ F.map c.snd = 𝟙 _ ≫ F.map c.snd
      erw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  have : IsIso (F.map c.snd) := ⟨⟨hl.lift d, hl2, hr⟩⟩
  have h := Functor.congr_hom hFG.symm c.snd
  have : IsIso ((F ⋙ G).map c.snd) := by
    change IsIso (G.map (F.map c.snd))
    infer_instance
  refine (?_ : IsIso ((𝟭 _).map c.snd))
  rw [h]
  infer_instance

instance (X : Orbispace.{u}) : IsIso ((ptFan X).π.app ⟨.right⟩) := by
  change IsIso (𝟙 _)
  infer_instance

/-- `* × X = X` is a product in `h(OS)`. -/
def ptFanIsLimit (X : Orbispace.{u}) : IsLimit (ptFan X) :=
  isLimitOfSubsingleton _ fun _ φ ψ => hom_ext_pt₀ φ ψ

/-- **`Map_OS(*, X) = X`**: the internal mapping orbispace out of the terminal orbispace `*` is
`X` itself, with the product `* × X = X` and the evaluation `ev = id_X`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.4.1.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
def internalHomPt (X : Orbispace.{u}) : Orbispace.InternalHom pointOrbispace.{u} X where
  obj := X
  prod := ptFan X
  isProduct K := by
    have : IsIso (((hoFunctor.map (curry (snd K orbispaces.{u}))).toFunctor.mapCone
        (ptFan X)).π.app ⟨.right⟩) := by
      change IsIso ((hoFunctor.map (curry (snd K orbispaces.{u}))).toFunctor.map (𝟙 _))
      infer_instance
    exact ⟨isLimitOfSubsingleton _ fun _ φ ψ => hom_ext_pt K φ ψ⟩
  isLimit := ptFanIsLimit X
  ev := 𝟙 _
  bijective Z c hc := by
    obtain ⟨i, hi1, hi2⟩ := (isIso_snd_of_isProductCone c hc).out
    have key : ∀ f : hoObj Z ⟶ hoObj X,
        (ptFanIsLimit X).lift (BinaryFan.mk c.fst (c.snd ≫ f)) ≫ 𝟙 _ = c.snd ≫ f := fun f => by
      exact (ptFanIsLimit X).fac (BinaryFan.mk c.fst (c.snd ≫ f)) ⟨.right⟩
    refine ⟨fun f f' h => ?_, fun g => ⟨i ≫ g, ?_⟩⟩
    · have h' := congrArg (i ≫ ·) ((key f).symm.trans (h.trans (key f')))
      erw [← Category.assoc, ← Category.assoc, hi2, Category.id_comp, Category.id_comp] at h'
      exact h'
    · exact (key _).trans (by erw [← Category.assoc, hi1, Category.id_comp])

/-- See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.4.1.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
def ih (X : Orbispace.{u}) : Orbispace.InternalHom pointOrbispace.{u} X := internalHomPt X

/-- The degenerate witness, closed: `Map_OS(*, *) = *`, at the terminal orbispace `*` on both
sides (no binders), with the product `* × * = *` and `ev = id`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.4.1.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
def ihPt : Orbispace.InternalHom pointOrbispace.{u} pointOrbispace.{u} :=
  internalHomPt pointOrbispace.{u}

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_yonedaEquiv_const (X : Type u) {m : ℕ}
    (g : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)
    (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_const (X : Type u) :
    SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (Opposite.op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_yonedaEquiv_const, app_eq_yonedaEquiv_const] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : X := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := (Functor.const _).obj X) (n := ⦋n + 1⦌)).symm x,
    fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv_const X (SSet.stdSimplex.δ j ≫ _) (Opposite.op ⦋n⦌)
    (SSet.yonedaEquiv (𝟙 _)), NatTrans.comp_app_apply, app_eq_yonedaEquiv_const,
    Equiv.apply_symm_apply, key]

/-- The two-point space `S⁰`: the constant simplicial set on `Bool`, a Kan complex. -/
def sphereZeroKan : Kan.{0} :=
  ⟨(Functor.const SimplexCategoryᵒᵖ).obj Bool, kanComplex_const Bool⟩

/-- The constant orbispace `S⁰_` on the two-point space: `T ↦ S⁰` for every `T ∈ T`. -/
def sphereZeroOrbispace : Orbispace.{0} :=
  Orbispace.const (kanComplexNerve.vertexOf sphereZeroKan)

/-- **`Map_OS(*, S⁰_) = S⁰_`**, every parameter concrete: the internal mapping orbispace from the
terminal orbispace `*` into the constant orbispace on the two-point space `S⁰` is `S⁰_` itself,
with the ∞-categorical product `* × S⁰_ = S⁰_` and `ev = id`; the universal property is proved
against every product cone `* × Z`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.4.1.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
def internalHomPtSphereZero : Orbispace.InternalHom pointOrbispace.{0} sphereZeroOrbispace :=
  internalHomPt sphereZeroOrbispace

/-- See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.4.1.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
def ms : Orbispace.InternalHom pointOrbispace.{0} sphereZeroOrbispace := internalHomPtSphereZero

end HT.Witnesses.AlgebraicTopology.Orbispace.Basic
