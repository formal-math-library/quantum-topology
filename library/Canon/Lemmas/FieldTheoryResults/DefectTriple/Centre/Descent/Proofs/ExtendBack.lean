/-
Extending simplices of a slice backwards along an arrow.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.FibreUnit

/-!
# Extending simplices of a slice backwards along an arrow

An arrow `f : W ⟶ U` of a simplicial category extends every simplex of the fibre over `U` of the
slice over `y` to a prism: at time `0` it is its composite with `f`, at time `1` itself, and
forgetting `y` it is the edge of `f`.  It is a section of evaluation at time `1` of the arrows in
the slice over that edge.

## Main definitions and results

* `SSet.coneSlice.edgeOf`: the edge of an arrow, as a map of the interval to the coherent nerve.
* `SSet.coneSlice.exists_eq_edgeOf`: every edge is the edge of an arrow.
* `SSet.coneSlice.backCylinder`: the prisms, with their ends, images and landing.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd)
open CategoryTheory.SimplicialNerve.HornFilling (pt le_of_chain)
open Canon.coherentNerve (Chain cube cubeSpace cubeSpaceMap cubePart)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' L L' : SimplexCategoryᵒᵖ}

theorem endsHom_mid_const {A B : C} (φ : A ⟶ B) {a b c : Fin 2} (hab : a ≤ b) (hbc : b ≤ c) :
    endsHom (constSimplex φ L) a c (hab.trans hbc) =
      sComp (endsHom (constSimplex φ L) a b hab) (endsHom (constSimplex φ L) b c hbc) :=
  endsHom_comp hab hbc (fun _ _ ↦ rfl) fun _ ↦ rfl

variable {W U y : (SimplicialNerve C) _⦋0⦌} (f : point W ⟶ point U)

/-- The diagram of the edge of an arrow on the vertices of a simplex of the interval. -/
def edgeDiagram (e : (Δ[1] : SSet.{max w v}).obj m) :
    Diagram fun a : ULift.{v} (Fin (m.unop.len + 1)) ↦
      ends (point W) (point U) ((stdSimplex.objEquiv e).toOrderHom a.down) where
  app a b L p := endsHom (constSimplex f L) _ _
    ((stdSimplex.objEquiv e).toOrderHom.monotone (le_of_chain (x := a.down) (y := b.down) p))
  app_map a b _ _ g p := by
    rw [endsHom_map, map_constSimplex]
  app_id a L := endsHom_self _ _ _
  app_comp a b c L p q := endsHom_mid_const f _ _

/-- The edge of an arrow. -/
def edgeOf : (Δ[1] : SSet.{max w v}) ⟶ SimplicialNerve C where
  app _ := ↾fun e ↦ (edgeDiagram f e).toFunctor
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    simplex_ext (fun _ ↦ rfl) fun _ _ _ _ ↦ HEq.rfl

/-- Every edge is the edge of an arrow between its ends. -/
theorem exists_eq_edgeOf (E : (Δ[1] : SSet.{max w v}) ⟶ SimplicialNerve C)
    (h₀ : E.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = W)
    (h₁ : E.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = U) :
    ∃ f, E = edgeOf (W := W) (U := U) f := by
  let σ : (SimplicialNerve C).obj (op ⦋1⦌) := yonedaEquiv E
  have hv : ∀ (i : Fin 2) (x : (SimplicialNerve C) _⦋0⦌),
      E.app _ (stdSimplex.obj₀Equiv.symm i) = x → σ.obj (pt i) = point x := by
    rintro i _ rfl
    have e : E.app _ (stdSimplex.obj₀Equiv.symm i) =
        (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ := by
      refine (congrArg _ ?_).trans (NatTrans.naturality_apply E
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      exact stdSimplex.ext _ _ fun _ ↦ rfl
    rw [e]
    rfl
  have e₀ := hv 0 W h₀
  have e₁ := hv 1 U h₁
  let p₀ : SimplicialNerve.HornFilling.Chain.{v} (0 : Fin 2) (1 : Fin 2) (op ⦋0⦌) :=
    SimplicialNerve.HornFilling.mkChain (fun _ ↦
      { I := {a | a.down = 0 ∨ a.down = 1}
        left := Or.inl rfl
        right := Or.inr rfl
        left_le := fun a _ ↦ ULift.down_le.1 (Fin.zero_le _)
        le_right := fun a _ ↦ ULift.down_le.1 (Fin.le_last _) }) fun _ _ _ _ h ↦ h
  let f₀ : point W ⟶ point U :=
    (SimplicialCategory.homEquiv' _ _).symm (castHom e₀ e₁ (value σ p₀))
  refine ⟨f₀, yonedaEquiv.injective (simplex_ext (fun a ↦ ?_) fun a b L p ↦ ?_)⟩
  · fin_cases a
    · exact e₀
    · exact e₁
  · have hp : ∀ {a b : Fin 2} (p : SimplicialNerve.HornFilling.Chain.{v} a b L) (ha : a = 0)
        (hb : b = 1), value σ p ≍ constSimplex f₀ L := by
      intro a b p ha hb
      subst ha hb
      have hp₀ : p = (nerve _).map (SimplexCategory.const L.unop ⦋0⦌ 0).op p₀ :=
        SimplicialNerve.HornFilling.chain_ext fun k ↦ Set.ext fun c ↦ by
          refine ⟨fun _ ↦ ?_, fun hc ↦ ?_⟩
          · obtain ⟨c⟩ := c
            rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with h | h
            · exact Or.inl h
            · exact Or.inr h
          · rcases hc with h | h
            · exact (ULift.ext _ _ h : c = ⟨0⟩) ▸ (p.obj k).left
            · exact (ULift.ext _ _ h : c = ⟨1⟩) ▸ (p.obj k).right
      rw [hp₀]
      refine
        (heq_of_eq
          (NatTrans.naturality_apply (σ.map (pt (0 : Fin 2)) (pt (1 : Fin 2))) _ p₀)).trans ?_
      refine HEq.trans (b := (SimplicialCategory.sHom (point W) (point U)).map
        (SimplexCategory.const L.unop ⦋0⦌ 0).op (castHom e₀ e₁ (value σ p₀))) ?_ (heq_of_eq ?_)
      · rw [map_castHom]
        exact (castHom_heq _ _ _).symm
      · rw [show castHom e₀ e₁ (value σ p₀) = SimplicialCategory.homEquiv' _ _ f₀ from
          (Equiv.apply_symm_apply _ _).symm]
        rfl
    rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
    · exact (heq_of_eq (value_self σ p)).trans ((sId_heq e₀).trans
        (heq_of_eq (value_self (yonedaEquiv (edgeOf f₀)) p)).symm)
    · exact hp p rfl rfl
    · exact absurd (le_of_chain p) (by decide)
    · exact (heq_of_eq (value_self σ p)).trans ((sId_heq e₁).trans
        (heq_of_eq (value_self (yonedaEquiv (edgeOf f₀)) p)).symm)

/-- The three objects, by position. -/
def thirds (A B D : C) : Fin 3 → C :=
  Fin.cons A (Fin.cons B (Fin.cons D finZeroElim))

/-- The maps between three objects given by an arrow and one simplex of maps. -/
def thirdsHom {A B D : C} (φ : A ⟶ B) (ψ : (SimplicialCategory.sHom B D).obj L) :
    ∀ a b : Fin 3, a ≤ b → (SimplicialCategory.sHom (thirds A B D a) (thirds A B D b)).obj L
  | 0, 0, _ => sId A L
  | 0, 1, _ => constSimplex φ L
  | 0, 2, _ => sComp (constSimplex φ L) ψ
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => sId B L
  | 1, 2, _ => ψ
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => sId D L

theorem thirdsHom_map {A B D : C} (φ : A ⟶ B) (g : L ⟶ L')
    (ψ : (SimplicialCategory.sHom B D).obj L) (a b : Fin 3) (h : a ≤ b) :
    (SimplicialCategory.sHom (thirds A B D a) (thirds A B D b)).map g (thirdsHom φ ψ a b h) =
      thirdsHom φ ((SimplicialCategory.sHom B D).map g ψ) a b h := by
  fin_cases a <;> fin_cases b
  · exact (NatTrans.naturality_apply (eId SSet.{v} A) g PUnit.unit).symm
  · exact map_constSimplex φ g
  · exact (sComp_map g _ _).trans (congrArg (sComp · _) (map_constSimplex φ g))
  · exact absurd h (show ¬ (1 : Fin 3) ≤ 0 by decide)
  · exact (NatTrans.naturality_apply (eId SSet.{v} B) g PUnit.unit).symm
  · rfl
  · exact absurd h (show ¬ (2 : Fin 3) ≤ 0 by decide)
  · exact absurd h (show ¬ (2 : Fin 3) ≤ 1 by decide)
  · exact (NatTrans.naturality_apply (eId SSet.{v} D) g PUnit.unit).symm

theorem thirdsHom_self {A B D : C} (φ : A ⟶ B) (ψ : (SimplicialCategory.sHom B D).obj L)
    (a : Fin 3) (h : a ≤ a) : thirdsHom φ ψ a a h = sId (thirds A B D a) L := by
  fin_cases a <;> rfl

theorem thirdsHom_comp {A B D : C} (φ : A ⟶ B)
    {ψ ψ' ψ'' : (SimplicialCategory.sHom B D).obj L} {a b c : Fin 3}
    (hab : a ≤ b) (hbc : b ≤ c) (h₀ : b ≠ 2 → c = 2 → ψ'' = ψ') (h₁ : b = 2 → ψ'' = ψ) :
    thirdsHom φ ψ'' a c (hab.trans hbc) =
      sComp (thirdsHom φ ψ a b hab) (thirdsHom φ ψ' b c hbc) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | (exact absurd hab (by decide))
    | (exact absurd hbc (by decide))
    | (obtain rfl := h₁ rfl; exact (sComp_id _).symm)
    | (obtain rfl := h₀ (by decide) rfl; exact (sId_comp _).symm)
    | (obtain rfl := h₀ (by decide) rfl; rfl)
    | (exact (sId_comp _).symm)
    | (exact (sComp_id _).symm)

/-- The position of a vertex of the cone over a simplex of the interval. -/
def backPos.{u'} (e : (Δ[1] : SSet.{u'}).obj m) : Fin (m.unop.len + 1 + 1) → Fin 3 :=
  Fin.lastCases 2 fun a ↦ ((stdSimplex.objEquiv e).toOrderHom a).castSucc

theorem backPos_last.{u'} (e : (Δ[1] : SSet.{u'}).obj m) : backPos e (Fin.last _) = 2 :=
  Fin.lastCases_last

theorem backPos_castSucc.{u'} (e : (Δ[1] : SSet.{u'}).obj m) (a : Fin (m.unop.len + 1)) :
    backPos e a.castSucc = ((stdSimplex.objEquiv e).toOrderHom a).castSucc :=
  Fin.lastCases_castSucc a

theorem backPos_mono.{u'} (e : (Δ[1] : SSet.{u'}).obj m) : Monotone (backPos e) := fun i j h ↦ by
  induction j using Fin.lastCases with
  | last => exact (backPos_last e).symm ▸ Fin.le_last _
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
    | cast i =>
      rw [backPos_castSucc, backPos_castSucc, Fin.castSucc_le_castSucc_iff]
      exact (stdSimplex.objEquiv e).toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h)

/-- The diagram of the prism over a map of chains. -/
def backDiagram (e : (Δ[1] : SSet.{max w v}).obj m) (h : cube.obj m.unop ⟶ homSpace U y) :
    Diagram fun a : ULift.{v} (Fin (m.unop.len + 1 + 1)) ↦
      thirds (point W) (point U) (point y) (backPos e a.down) where
  app a b L p := thirdsHom f (ULift.down (h.app L (chainOf (a := a.down) (b := b.down) p)))
    _ _ (backPos_mono e (le_of_chain (x := a.down) (y := b.down) p))
  app_map a b L L' g p := by
    refine Eq.trans ?_ (thirdsHom_map f g _ _ _ _).symm
    refine congrArg (fun φ ↦ thirdsHom f φ _ _ _) ?_
    refine (congrArg (fun T ↦ ULift.down (h.app L' T)) (chainOf_map g p)).trans ?_
    exact congrArg ULift.down (NatTrans.naturality_apply h g (chainOf p))
  app_id a L := thirdsHom_self _ _ _ _
  app_comp a b c L p q := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    refine thirdsHom_comp f (backPos_mono e (le_of_chain p)) (backPos_mono e (le_of_chain q))
      (fun hb _ ↦ ?_) fun hb ↦ ?_
    · induction b using Fin.lastCases with
      | last => exact absurd (backPos_last e) hb
      | cast b => exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_concat_castSucc p q)
    · induction b using Fin.lastCases with
      | last => exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_concat_last p q)
      | cast b =>
        exact absurd ((backPos_castSucc e b).symm.trans hb)
          (Fin.castSucc_lt_last _).ne

/-- The prism over a map of chains, in the slice. -/
def backSimplex (e : (Δ[1] : SSet.{max w v}).obj m) (h : cube.obj m.unop ⟶ homSpace U y) :
    (overVertex y).obj m :=
  ⟨(backDiagram f e h).toFunctor, vertex_ext <| by
    show thirds (point W) (point U) (point y) (backPos e (Fin.last _)) = _
    rw [backPos_last]
    rfl⟩

theorem backSimplex_obj (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : cube.obj m.unop ⟶ homSpace U y) (a : Fin (m.unop.len + 1)) :
    (backSimplex f e h).1.obj (pt a.castSucc) =
      ends (point W) (point U) ((stdSimplex.objEquiv e).toOrderHom a) := by
  show thirds (point W) (point U) (point y) (backPos e a.castSucc) = _
  rw [backPos_castSucc]
  generalize (stdSimplex.objEquiv e).toOrderHom a = i
  fin_cases i <;> rfl

theorem thirdsHom_heq {A B D : C} (φ : A ⟶ B) {ψ ψ' : (SimplicialCategory.sHom B D).obj L}
    {a a' b b' : Fin 3} (ha : a = a') (hb : b = b') (hψ : a ≠ 2 → b = 2 → ψ = ψ')
    (h : a ≤ b) (h' : a' ≤ b') : thirdsHom φ ψ a b h ≍ thirdsHom φ ψ' a' b' h' := by
  subst ha hb
  refine heq_of_eq ?_
  match a, b with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, 2 => exact congrArg (sComp _) (hψ (by decide) rfl)
  | 1, 0 => exact absurd h (by decide)
  | 1, 1 => rfl
  | 1, 2 => exact hψ (by decide) rfl
  | 2, 0 => exact absurd h (by decide)
  | 2, 1 => exact absurd h (by decide)
  | 2, 2 => rfl

/-- The value on a chain to the last vertex of a simplex given by a map of chains. -/
theorem value_ofCube_heq {z : (SimplicialNerve C) _⦋0⦌} (h : cube.obj m.unop ⟶ homSpace z y)
    {a : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L) :
    value (ofCube h).1 p ≍ (h.app L (chainOf p)).down :=
  endsHom_heq_of_eq (endOf_castSucc a) (endOf_last _) _

theorem map_ofCube (g : m ⟶ m') {z : (SimplicialNerve C) _⦋0⦌}
    (h : cube.obj m.unop ⟶ homSpace z y) :
    (overVertex y).map g (ofCube h) = ofCube (cube.map g.unop ≫ h) := by
  let σ : (vertexFibre (overVertex.forget y) (yonedaEquiv.symm z) : SSet.{max w v}).obj m :=
    ⟨ofCube h, ofCube_mem h⟩
  have hv : valueMap ((vertexFibre (overVertex.forget y) (yonedaEquiv.symm z) :
      SSet.{max w v}).map g σ) = cube.map g.unop ≫ valueMap σ := by
    refine SSet.hom_ext fun L ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun (T : Chain.{max w v} m'.unop L) ↦ ?_
    exact congrArg ULift.up (chainValue_map σ.2 g T)
  rw [valueMap_ofCube h] at hv
  rw [← hv, ofCube_valueMap]
  rfl

theorem backPos_map.{u'} (g : m ⟶ m') (e : (Δ[1] : SSet.{u'}).obj m)
    (a : Fin (m'.unop.len + 1 + 1)) :
    backPos e ((overVertex.extendLast g.unop).toOrderHom a) =
      backPos ((Δ[1] : SSet.{u'}).map g e) a := by
  induction a using Fin.lastCases with
  | last => rw [overVertex.extendLast_last, backPos_last, backPos_last]
  | cast a =>
    rw [overVertex.extendLast_castSucc, backPos_castSucc, backPos_castSucc]
    rfl

theorem map_backSimplex (g : m ⟶ m') (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : cube.obj m.unop ⟶ homSpace U y) :
    (overVertex y).map g (backSimplex f e h) =
      backSimplex f ((Δ[1] : SSet.{max w v}).map g e) (cube.map g.unop ≫ h) := by
  refine Subtype.ext (simplex_ext
    (fun a ↦ congrArg (thirds (point W) (point U) (point y)) (backPos_map g e a)) fun a b L p ↦ ?_)
  refine thirdsHom_heq f (backPos_map g e a) (backPos_map g e b) (fun ha hb ↦ ?_) _ _
  induction a using Fin.lastCases with
  | last => exact absurd ((backPos_map g e _).trans (backPos_last _)) ha
  | cast a =>
    obtain rfl : b = Fin.last _ := by
      by_contra hne
      obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hne
      exact (Fin.castSucc_lt_last _).ne
        ((backPos_castSucc _ b).symm.trans ((backPos_map g e _).symm.trans hb))
    have key : ∀ {c c' : Fin (m.unop.len + 1 + 1)} {a' : Fin (m.unop.len + 1)}
        (_ : c = a'.castSucc) (_ : c' = Fin.last _)
        (q : SimplicialNerve.HornFilling.Chain.{v} c c' L),
        value (ofCube h).1 q ≍ (h.app L (chainOf q)).down := by
      rintro c c' a' rfl rfl q
      exact value_ofCube_heq h q
    refine eq_of_heq ((key (overVertex.extendLast_castSucc g.unop a)
      (overVertex.extendLast_last g.unop) _).symm.trans ?_)
    refine HEq.trans (b := value ((overVertex y).map g (ofCube h)).1 p) HEq.rfl ?_
    rw [map_ofCube]
    exact value_ofCube_heq _ p

/-- Composition of the maps into the vertex with an arrow. -/
def precompHom (y : (SimplicialNerve C) _⦋0⦌) : homSpace U y ⟶ homSpace W y where
  app L := ↾fun z ↦ ULift.up (sComp (constSimplex f L) z.down)
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine congrArg ULift.up (Eq.symm ?_)
    exact (sComp_map g _ _).trans (congrArg (sComp · _) (map_constSimplex f g))

/-- The prisms, as a cylinder on the cube space of the maps into the vertex. -/
def backCylinder (y : (SimplicialNerve C) _⦋0⦌) :
    (Δ[1] : SSet.{max w v}) ⊗ cubeSpace (homSpace U y) ⟶ overVertex y where
  app _ := ↾fun z ↦ backSimplex f z.1 z.2
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun z ↦ (map_backSimplex f g z.1 z.2).symm

theorem backSimplex_zero (e : (Δ[1] : SSet.{max w v}).obj m)
    (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0) (h : cube.obj m.unop ⟶ homSpace U y) :
    backSimplex f e h = ofCube (h ≫ precompHom f y) := by
  have ho : ∀ a : Fin (m.unop.len + 1), backPos e a.castSucc = 0 := fun a ↦ by
    rw [backPos_castSucc, he]
    rfl
  refine Subtype.ext (simplex_ext (fun a ↦ ?_) fun a b L p ↦ ?_)
  · induction a using Fin.lastCases with
    | last => exact (last_obj (backSimplex f e h)).trans (last_obj (ofCube _)).symm
    | cast a =>
      rw [backSimplex_obj, he, ofCube_obj]
      rfl
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        exact ((heq_of_eq (value_self _ p)).trans (sId_heq ((last_obj (backSimplex f e h)).trans
          (last_obj (ofCube _)).symm))).trans (heq_of_eq (value_self _ p)).symm
      | cast a =>
        refine HEq.trans ?_ (value_ofCube_heq _ p).symm
        exact thirdsHom_heq f (ho a) (backPos_last e) (fun _ _ ↦ rfl) _ (by decide)
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        refine (thirdsHom_heq f (ψ' := (h.app L (chainOf p)).down) (ho a) (ho b)
          (fun _ h ↦ absurd ((ho b).symm.trans h) (by decide)) _ le_rfl).trans ?_
        exact (endsHom_heq_sId _ (endOf_castSucc a) (endOf_castSucc b) _).symm

theorem backSimplex_one (e : (Δ[1] : SSet.{max w v}).obj m)
    (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1) (h : cube.obj m.unop ⟶ homSpace U y) :
    backSimplex f e h = ofCube h := by
  have ho : ∀ a : Fin (m.unop.len + 1), backPos e a.castSucc = 1 := fun a ↦ by
    rw [backPos_castSucc, he]
    rfl
  refine Subtype.ext (simplex_ext (fun a ↦ ?_) fun a b L p ↦ ?_)
  · induction a using Fin.lastCases with
    | last => exact (last_obj (backSimplex f e h)).trans (last_obj (ofCube h)).symm
    | cast a =>
      rw [backSimplex_obj, he, ofCube_obj]
      rfl
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        exact ((heq_of_eq (value_self _ p)).trans (sId_heq ((last_obj (backSimplex f e h)).trans
          (last_obj (ofCube h)).symm))).trans (heq_of_eq (value_self _ p)).symm
      | cast a =>
        refine HEq.trans ?_ (value_ofCube_heq _ p).symm
        exact thirdsHom_heq f (ho a) (backPos_last e) (fun _ _ ↦ rfl) _ (by decide)
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        refine (thirdsHom_heq f (ψ' := (h.app L (chainOf p)).down) (ho a) (ho b)
          (fun _ h ↦ absurd ((ho b).symm.trans h) (by decide)) _ le_rfl).trans ?_
        exact (endsHom_heq_sId _ (endOf_castSucc a) (endOf_castSucc b) _).symm

/-- Forgetting the vertex gives the edge of the arrow. -/
theorem backCylinder_forget (y : (SimplicialNerve C) _⦋0⦌) :
    backCylinder f y ≫ overVertex.forget y = fst _ _ ≫ edgeOf f := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨e, h⟩ ↦ ?_
  refine simplex_ext (fun a ↦ ?_) fun a b L p ↦ ?_
  · show (backSimplex f e h).1.obj (pt ((overVertex.initialFace m.unop).toOrderHom a)) = _
    exact backSimplex_obj f e h a
  · have key : ∀ {i j : Fin 2} (hij : i ≤ j) {c c' : Fin (m.unop.len + 1 + 1)}
        (q : SimplicialNerve.HornFilling.Chain.{v} c c' L) (_ : backPos e c = i.castSucc)
        (_ : backPos e c' = j.castSucc),
        value (backSimplex f e h).1 q ≍ endsHom (constSimplex f L) i j hij := by
      intro i j hij c c' q hi hj
      refine (thirdsHom_heq f (ψ' := (h.app L (chainOf q)).down) hi hj
        (fun _ h ↦ absurd (hj.symm.trans h) (Fin.castSucc_lt_last j).ne) _
          (Fin.castSucc_le_castSucc_iff.2 hij)).trans ?_
      fin_cases i <;> fin_cases j <;>
        exact HEq.rfl
    exact key ((stdSimplex.objEquiv e).toOrderHom.monotone (le_of_chain p))
      (((SimplicialThickening.functor
        (overVertex.initialFace m.unop).toOrderHom.uliftMap).map (pt a) (pt b)).app L p)
      (backPos_castSucc e a) (backPos_castSucc e b)

/-- The prisms over maps into a part land in parts into which composing with the arrow takes
it. -/
theorem backSimplex_mem_landing
    {P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex}
    (hP : ∀ {L} (g : (SimplicialCategory.sHom (point U) (point y)).obj L),
      g ∈ (P _).obj L → sComp (constSimplex f L) g ∈ (P _).obj L)
    (e : (Δ[1] : SSet.{max w v}).obj m) (h : cube.obj m.unop ⟶ homSpace U y)
    (hh : ∀ L T, (h.app L T).down ∈ (P _).obj L) :
    backSimplex f e h ∈ (landing P).obj m := by
  intro a L p
  have hp : ∀ (i : Fin 2), (stdSimplex.objEquiv e).toOrderHom a = i →
      leg (backSimplex f e h) p ≍
        thirdsHom f (h.app L (chainOf p)).down i.castSucc 2 (Fin.le_last _) := fun i hi ↦
    (leg_heq _ p).trans (thirdsHom_heq f ((backPos_castSucc e a).trans (congrArg Fin.castSucc hi))
      (backPos_last e) (fun _ _ ↦ rfl) _ _)
  have hobj : ∀ (i : Fin 2), (stdSimplex.objEquiv e).toOrderHom a = i →
      (backSimplex f e h).1.obj (pt a.castSucc) = ends (point W) (point U) i := fun i hi ↦
    (backSimplex_obj f e h a).trans (congrArg _ hi)
  rcases Fin.exists_fin_two.1 ⟨(stdSimplex.objEquiv e).toOrderHom a, rfl⟩ with hi | hi
  · exact (mem_of_heq (P := P)
      (f' := sComp (constSimplex f L) (h.app L (chainOf p)).down) (hobj 0 hi) (hp 0 hi)).2
        (hP _ (hh L _))
  · exact (mem_of_heq (P := P) (f' := (h.app L (chainOf p)).down) (hobj 1 hi) (hp 1 hi)).2
      (hh L _)

end SSet.coneSlice
