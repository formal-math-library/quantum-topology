/-
Conjugation of coloured G-graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionConj
import Canon.Lemmas.Surface.MapOfEqConj

/-!
# Conjugation of coloured `G`-graphs

A coloured `G`-graph can be conjugated by an element `κ` of `G`.  The manifold and the ribbon graph
are kept, the elements of all detours are conjugated by `κ`, and `κ` acts on the colours.

## Main definitions

* `FurtherTheory.GraphHQFT.conjugationMap`: the self-map of `X` that conjugates its fundamental
  group.
* `FurtherTheory.GraphHQFT.ColouredXGraph.conjugate`: conjugation of a coloured `G`-graph.
* `FurtherTheory.GraphHQFT.ColouredXGraph.conjugateOn`: conjugation of a part of it.
-/

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- The self-maps of the pointed space `(X, x)` that act on its fundamental group `G` by
`α ↦ c α c⁻¹`. -/
def InnerMap (φ : FundamentalGroup.Concat X x ≃* G) (c : G) : Type v' :=
  {h : BasedMap X x X {x} // ∀ α, φ (.map h.1 (h.2 x rfl) α) = c * φ α * c⁻¹}

open Classical in
/-- The self-map of `(X, x)` that acts on `G` by `α ↦ κ⁻¹ α κ`, which is unique up to homotopy.  It
is given with the element `κ⁻¹`.

If there is no such map, or if two of them are not homotopic, the identity takes its place and `1`
that of `κ⁻¹`. -/
def conjugationMap (φ : FundamentalGroup.Concat X x ≃* G) (κ : G) : Σ c : G, InnerMap φ c :=
  if h : ∃ a : InnerMap φ κ⁻¹, ∀ b : InnerMap φ κ⁻¹, b.1.1.HomotopicRel a.1.1 {x} then
    ⟨κ⁻¹, h.choose⟩
  else ⟨1, ⟨.id X, fun _ h => h⟩, fun α => by
    rw [one_mul, inv_one, mul_one]
    exact congrArg φ (congrArg MulOpposite.op (Surface.MapOfEq.mapOfEq_id _))⟩

theorem InnerMap.elem {φ : FundamentalGroup.Concat X x ≃* G} {c : G} (h : InnerMap φ c)
    (γ : Path.Homotopic.Quotient x x) :
    φ (.op (FundamentalGroup.fromPath
        ((γ.map h.1.1).cast (h.1.2 x rfl).symm (h.1.2 x rfl).symm))) =
      c * φ (.op (FundamentalGroup.fromPath γ)) * c⁻¹ := by
  rw [← FundamentalGroup.mapOfEq_apply]
  exact h.2 (.op γ)

section Maps

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

/-- The composite `h g` of a map `g` to the pointed space `(X, x)` and a self-map `h` of it. -/
def compMap (h : BasedMap X x X {x}) (g : BasedMap X x Y A) : BasedMap X x Y A :=
  ⟨h.1.comp g.1, fun p hp => (congrArg h.1 (g.2 p hp)).trans (h.2 x rfl)⟩

/-- The same for the homotopy class of `g`. -/
def compClass (h : BasedMap X x X {x}) :
    BasedMap.HomotopyClass X x Y A → BasedMap.HomotopyClass X x Y A :=
  Quotient.map (compMap h) fun _ _ H => ContinuousMap.HomotopicRel.comp_continuousMap H h.1

open Classical in
/-- The map that is `f` on the open and closed set `D` and `g` elsewhere. -/
def piecewiseMap (D : Clopens Y) (f g : BasedMap X x Y A) : BasedMap X x Y A :=
  ⟨⟨fun y => if y ∈ D then f.1 y else g.1 y, continuous_if (by simp [D.isClopen.frontier_eq])
      f.1.continuous.continuousOn g.1.continuous.continuousOn⟩,
    fun p hp => by
      show ite _ (f.1 p) (g.1 p) = x
      rw [f.2 p hp, g.2 p hp, ite_self]⟩

/-- The same for homotopy classes. -/
def piecewiseClass (D : Clopens Y) : BasedMap.HomotopyClass X x Y A →
    BasedMap.HomotopyClass X x Y A → BasedMap.HomotopyClass X x Y A :=
  Quotient.map₂ (piecewiseMap D) fun f f' ⟨F⟩ g g' ⟨F'⟩ => by
    classical
    have hD : IsClopen {q : unitInterval × Y | q.2 ∈ D} := D.isClopen.preimage continuous_snd
    refine ⟨⟨⟨⟨fun q => if q.2 ∈ D then F q else F' q, continuous_if (by simp [hD.frontier_eq])
      F.continuous.continuousOn F'.continuous.continuousOn⟩, fun y => ?_, fun y => ?_⟩,
        fun t y hy => ?_⟩⟩
    · simp [piecewiseMap]
    · simp [piecewiseMap]
    · simp [piecewiseMap, F.eq_fst t hy, F'.eq_fst t hy]

theorem mem_clopens_iff {p q : Y} (b : Path p q) (D : Clopens Y) (t : unitInterval) :
    b t ∈ D ↔ p ∈ D :=
  have h := (isPreconnected_range b.continuous).subset_isClopen D.isClopen
  ⟨fun ht => h ⟨b t, ⟨t, rfl⟩, ht⟩ ⟨0, b.source⟩, fun hp => h ⟨p, ⟨0, b.source⟩, hp⟩ ⟨t, rfl⟩⟩

end Maps

variable {φ : FundamentalGroup.Concat X x ≃* G} {c : G} {P : GGraph X x}

namespace GGraph

theorem elem_eq {f : BasedMap X x ↥P.graph.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
    (hf : BasedMap.HomotopyClass.mk f = P.mapClass) {p q : P.Point} (β : P.Detour p q) :
    elem φ β = φ (.op (FundamentalGroup.fromPath
      ((β.map f.1).cast (f.2 p.1 p.2).symm (f.2 q.1 q.2).symm))) := by
  unfold elem
  rw [← hf]
  rfl

/-- The conjugate of the `G`-graph `(M, Ω, g)`: the class `g` is composed with a self-map of `X`
that conjugates the fundamental group. -/
abbrev conjugate (P : GGraph X x) (h : InnerMap φ c) : GGraph X x :=
  { P with mapClass := compClass h.1 P.mapClass }

/-- The element of a detour is conjugated. -/
theorem elem_conjugate (h : InnerMap φ c) {p q : P.Point} (β : P.Detour p q) :
    elem φ (P := P.conjugate h) (p := p) (q := q) β = c * elem φ β * c⁻¹ := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
  have hf' : BasedMap.HomotopyClass.mk (compMap h.1 f) = (P.conjugate h).mapClass :=
    congrArg (compClass h.1) hf
  rw [elem_eq (P := P) hf, elem_eq (P := P.conjugate h) hf', ← h.elem]
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  rfl

end GGraph

open GGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C}

/-- The conjugate of a precolouring `u`: the colour of a track `γ` is `F_c (u_γ)`, and the
isomorphism of a detour `β`, whose element changes from `b` to `c b c⁻¹`, is

`F_c (u_βγ) ≅ F_c F_b (u_γ) ≅ F_{c b c⁻¹} F_c (u_γ)`. -/
def Precolouring.conjugate (u : Precolouring S φ P) (h : InnerMap φ c) :
    Precolouring S φ (P.conjugate h) where
  colour {p r} γ := (S.action.F c).obj (u.colour (p := p) (r := r) γ)
  colour_mem {p r} γ := by
    have := S.map_component c _ _ (u.colour_mem (p := p) (r := r) γ)
    rwa [show c * degree φ (P := P) γ * c⁻¹ = degree φ (P := P.conjugate h) γ from
      (elem_conjugate h _).symm] at this
  iso {p q r} β γ γ' hγ a ha :=
    (S.action.F c).mapIso (u.iso (p := p) (q := q) β γ γ' hγ _ rfl) ≪≫
      (S.action.γ _ _).app _ ≪≫
      (S.action.congrIso (by rw [← ha, elem_conjugate (P := P), inv_mul_cancel_right])).app _ ≪≫
      ((S.action.γ a c).app _).symm
  iso_refl {p r} γ hγ ha := by
    have ha' : elem φ (P := P) (p := p) (q := p) (.refl p.1) = 1 := by
      rw [elem_conjugate (P := P)] at ha
      exact conj_eq_one_iff.1 ha
    have key : ∀ b (hb : elem φ (P := P) (p := p) (q := p) (.refl p.1) = b) (h : c * b = 1 * c),
        S.action.conjIso h (u.iso (p := p) (q := p) (.refl p.1) γ γ hγ b hb) =
          (S.action.unitIso.app _).symm := fun b hb h' => by
      obtain rfl : 1 = b := ha'.symm.trans hb
      rw [u.iso_refl]
      exact S.action.conjIso_unitIso _ _
    exact key _ rfl _
  iso_trans {p q q' r} β δ γ γ' γ'' a b hβ hδ hβδ ha hb hab := by
    have hm : elem φ (P := P) β * elem φ (P := P) δ =
        elem φ (P := P) (p := p) (q := q') (β.trans δ) := by
      rw [elem_conjugate (P := P)] at ha hb hab
      rw [← ha, ← hb] at hab
      exact mul_right_cancel (b := c⁻¹) (by simpa [mul_assoc] using hab.symm)
    have key : ∀ m (hm : elem φ (P := P) β * elem φ (P := P) δ = m)
        (hc : elem φ (P := P) (p := p) (q := q') (β.trans δ) = m),
        u.iso (p := p) (q := q') (β.trans δ) γ γ'' hβδ m hc =
          S.action.compIso hm (u.iso β γ' γ'' hβ _ rfl) (u.iso δ γ γ' hδ _ rfl) := by
      rintro _ rfl hc
      exact (u.iso_trans β δ γ γ' γ'' _ _ hβ hδ hβδ rfl rfl hc).trans
        (S.action.compIso_rfl _ _).symm
    rw [← S.action.compIso_rfl, key _ hm rfl]
    exact S.action.conjIso_compIso _ _ _ _ _ _ _

variable [RightRigidCategory C]

/-- The isomorphism between the object of a base of a coupon for the conjugate of `u` and the value
of `F_c` on that for `u`. -/
def Precolouring.conjugateBase (u : Precolouring S φ P) (h : InnerMap φ c) {p : P.Point}
    {d : Fin P.graph.coupons} (γ : P.Track p (.inr d)) (top : Bool) :
    (u.conjugate h).base (p := p) (c := d) γ top ≅ (S.action.F c).obj (u.base γ top) :=
  tensorIso _ rfl fun _ => signedIso _ (Iso.refl _) rfl

/-- The conjugate of a colouring `(u, v)`: the morphism of a track `γ` of a coupon is
`F_c (v_γ)`. -/
def Colouring.conjugate (u : Colouring S φ P) (h : InnerMap φ c) :
    Colouring S φ (P.conjugate h) where
  toPrecolouring := u.toPrecolouring.conjugate h
  hom {p d} γ := (u.conjugateBase h γ false).hom ≫
    (S.action.F c).map (u.hom (p := p) (c := d) γ) ≫ (u.conjugateBase h γ true).inv
  hom_natural {p q d} β γ γ' hγ a ha := by
    have hc : c * elem φ (P := P) β = a * c := by
      rw [← ha, elem_conjugate (P := P), inv_mul_cancel_right]
    have key : ∀ top, S.action.compIso rfl
        ((u.toPrecolouring.conjugate h).baseIso β γ γ' hγ a ha top) (u.conjugateBase h γ top) =
          S.action.compIso hc (u.conjugateBase h γ' top)
            (u.baseIso (p := p) (q := q) β γ γ' hγ _ rfl top) := fun top =>
      compIso_signedTensorIso S.action hc (s := fun i => ((P.graph.legs d top).get i).2 != top)
        fun i => u.iso (p := p) (q := q) β (leg γ top i) (leg γ' top i)
          (by rw [← hγ]; exact trans_leg (P := P) β γ top i) _ rfl
    refine S.action.comp_hom_eq rfl (g := u.conjugateBase h γ false)
      (g' := u.conjugateBase h γ true) (m := u.hom (p := q) (c := d) γ) (by simp) ?_
    rw [key, key]
    exact comp_transIso_hom (S.action.mulIso hc) (by simp) (u.hom_natural β γ γ' hγ _ rfl)

/-- The **conjugate** `P^κ` of a coloured `G`-graph `P` by an element `κ` of `G`.

* The manifold and the graph are kept.  The class of maps to `X` is composed with the class of
  self-maps of `X` that acts on `G` by `α ↦ κ⁻¹ α κ`.  So the element `β` of a detour becomes
  `κ⁻¹ β κ`.  There is exactly one such class if `X` is a CW complex of type `K(G, 1)`, by
  `Supplements.GraphHQFT.exists_conjugationMap_eq_of_cwComplex`.
* The colour of a track `γ` becomes `φ_κ (u_γ)`.  The isomorphisms of detours and the morphisms of
  coupons are those of `P` under the functor `φ_κ`.

See more: turaev-virelizier-3-dimensional-homotopy p.14
Convention: `φ_κ` is the functor of `κ⁻¹`, see `Precolouring`; any pointed space in place of a `K(G, 1)`, where `1` takes the place of `κ` if no class of self-maps acts so or several do. -/
def ColouredXGraph.conjugate (P : ColouredXGraph S φ) (κ : G) : ColouredXGraph S φ :=
  ⟨P.toXGraph.conjugate (conjugationMap φ κ).2, P.colouring.conjugate (conjugationMap φ κ).2⟩

namespace GGraph

open Classical in
/-- Whether a base point lies in the part `D` of the manifold. -/
def side (D : Clopens P.space.W) (p : P.Point) : Bool :=
  decide ((p : P.space.W) ∈ D)

/-- The part of an open and closed set off the graph. -/
def offGraph (P : GGraph X x) (D : Clopens P.space.W) : Clopens ↥P.graph.supportᶜ :=
  ⟨Subtype.val ⁻¹' (D : Set P.space.W), D.isClopen.preimage continuous_subtype_val⟩

theorem side_eq (D : Clopens P.space.W) {p q : P.Point} (β : P.Detour p q) :
    side D q = side D p := by
  obtain ⟨b, -⟩ := Path.Homotopic.Quotient.mk_surjective β
  have h := mem_clopens_iff b (P.offGraph D) 1
  rw [b.target] at h
  exact decide_eq_decide.2 h

/-- The `G`-graph with the class of maps `m true` on the part `D` and `m false` on the rest. -/
abbrev piecewise (P : GGraph X x) (D : Clopens P.space.W) (m : Bool → BasedMap.HomotopyClass X x
    ↥P.graph.supportᶜ (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))) : GGraph X x :=
  { P with mapClass := piecewiseClass (P.offGraph D) (m true) (m false) }

end GGraph

section Piecewise

variable (D : Clopens P.space.W) {m : Bool → BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
  (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}

theorem GGraph.elem_piecewise {p q : P.Point} (β : P.Detour p q) :
    elem φ (P := P.piecewise D m) (p := p) (q := q) β =
      elem φ (P := { P with mapClass := m (side D p) }) (p := p) (q := q) β := by
  classical
  obtain ⟨f, hf⟩ := Quotient.exists_rep (m true)
  obtain ⟨g, hg⟩ := Quotient.exists_rep (m false)
  have h : BasedMap.HomotopyClass.mk (piecewiseMap (P.offGraph D) f g) =
      (P.piecewise D m).mapClass := by
    show _ = piecewiseClass (P.offGraph D) (m true) (m false)
    rw [← hf, ← hg]
    rfl
  rw [elem_eq (P := P.piecewise D m) h]
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  have hb := mem_clopens_iff b (P.offGraph D)
  by_cases hp : p.1 ∈ P.offGraph D
  · rw [show side D p = true from decide_eq_true hp,
      elem_eq (P := { P with mapClass := m true }) hf]
    exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => if_pos ((hb t).2 hp))))
  · rw [show side D p = false from decide_eq_false hp,
      elem_eq (P := { P with mapClass := m false }) hg]
    exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => if_neg (mt (hb t).1 hp))))

variable (v : ∀ b, Colouring S φ { P with mapClass := m b })

/-- The isomorphism of a detour for the colouring `v b`, which is `v b'`. -/
def pieceIso {b b' : Bool} (e : b' = b) {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G)
    (ha : elem φ (P := { P with mapClass := m b }) (p := p) (q := q) β = a) :
    (v b).colour (p := p) γ' ≅ (S.action.F a).obj ((v b').colour (p := q) γ) :=
  (v b).iso (p := p) (q := q) β γ γ' hγ a ha ≪≫ (S.action.F a).mapIso (eqToIso (by rw [e]))

theorem pieceIso_rfl {b : Bool} {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G)
    (ha : elem φ (P := { P with mapClass := m b }) (p := p) (q := q) β = a) :
    pieceIso v rfl β γ γ' hγ a ha = (v b).iso (p := p) (q := q) β γ γ' hγ a ha := by
  simp [pieceIso]

theorem pieceIso_trans {b₁ b₂ b₃ : Bool} (e₁ : b₂ = b₁) (e₂ : b₃ = b₂) (e₃ : b₃ = b₁)
    {p q q' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (δ : P.Detour q q')
    (γ : P.Track q' (.inl r)) (γ' : P.Track q (.inl r)) (γ'' : P.Track p (.inl r)) (a b : G)
    (hβ hδ hβδ ha hb hab) :
    pieceIso v e₃ (p := p) (q := q') (β.trans δ) γ γ'' hβδ (a * b) hab =
      pieceIso v e₁ β γ' γ'' hβ a ha ≪≫ (S.action.F a).mapIso (pieceIso v e₂ δ γ γ' hδ b hb) ≪≫
        (S.action.γ a b).app ((v b₃).colour (p := q') γ) := by
  subst e₁ e₂
  simp only [pieceIso_rfl]
  exact (v _).iso_trans β δ γ γ' γ'' a b hβ hδ hβδ ha hb hab

theorem pieceIso_natural {b b' : Bool} (e : b' = b) {p q : P.Point} {c : Fin P.graph.coupons}
    (β : P.Detour p q) (γ : P.Track q (.inr c)) (γ' : P.Track p (.inr c)) (hγ : β.trans γ = γ')
    (a : G) (ha : elem φ (P := { P with mapClass := m b }) (p := p) (q := q) β = a) :
    let E (top : Bool) : (v b).base (p := p) γ' top ≅
        (S.action.F a).obj ((v b').base (p := q) γ top) :=
      tensorIso _ rfl fun i => signedIso _ (pieceIso v e β (leg γ top i) (leg γ' top i)
        (by rw [← hγ, trans_leg]) a ha) rfl
    (v b).hom (p := p) γ' ≫ (E true).hom =
      (E false).hom ≫ (S.action.F a).map ((v b').hom (p := q) γ) := by
  subst e
  simp only [pieceIso_rfl]
  exact (v _).hom_natural β γ γ' hγ a ha

/-- The colouring that is `v true` on the part `D` and `v false` on the rest. -/
def Colouring.piecewise : Colouring S φ (P.piecewise D m) where
  colour {p r} γ := (v (side D p)).colour (p := p) (r := r) γ
  colour_mem {p r} γ := by
    have := (v (side D p)).colour_mem (p := p) (r := r) γ
    rwa [show degree φ (P := { P with mapClass := m (side D p) }) γ =
      degree φ (P := P.piecewise D m) γ from (elem_piecewise D _).symm] at this
  iso {p q r} β γ γ' hγ a ha :=
    pieceIso v (side_eq D β) β γ γ' hγ a ((elem_piecewise D β).symm.trans ha)
  iso_refl {p r} γ hγ ha := (pieceIso_rfl v _ _ _ _ _ _).trans ((v (side D p)).iso_refl γ hγ _)
  iso_trans {p q q' r} β δ γ γ' γ'' a b hβ hδ hβδ ha hb hab :=
    pieceIso_trans v (side_eq D β) (side_eq D δ) _ β δ γ γ' γ'' a b hβ hδ hβδ _ _ _
  hom {p c} γ := (v (side D p)).hom (p := p) (c := c) γ
  hom_natural {p q c} β γ γ' hγ a ha := pieceIso_natural v (side_eq D β) β γ γ' hγ a _

end Piecewise

/-- The coloured `G`-graph `P` with the part in `D` **conjugated** by `κ` and the rest unchanged, for
an open and closed set `D` of the manifold.

See more: turaev-virelizier-3-dimensional-homotopy p.21
Convention: `D` is any union of components; the source takes one closed component that meets the graph, which is asked for in `ColouredCobordism.SameMorphism`. -/
def ColouredXGraph.conjugateOn (P : ColouredXGraph S φ) (κ : G) (D : Clopens P.space.W) :
    ColouredXGraph S φ :=
  ⟨P.toXGraph.piecewise D fun b => bif b then (P.conjugate κ).mapClass else P.mapClass,
    .piecewise D fun
      | true => (P.conjugate κ).colouring
      | false => P.colouring⟩

end FurtherTheory.GraphHQFT
