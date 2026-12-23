import Canon.AlgebraicTopology.Quasicategory.Seq.Cartesian
import Canon.AlgebraicTopology.Quasicategory.Seq.Sanity
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval SeqSanity
open CategoryTheory.SimplicialObject

namespace CartesianSanity

/-- The terminal simplicial space. -/
abbrev pt : SimplicialObject TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit)

/-- The functor from the walking arrow to the point. -/
def toPt : walkingArrow ⟶ pt where
  app n :=
    letI : TopologicalSpace ((nerve (Fin 2)).obj n) := ⊥
    TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  naturality _ _ _ := rfl

/-- The edge `0 → 1` of the walking arrow. -/
def arrowEdge : walkingArrow _⦋1⦌ :=
  (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)) : ComposableArrows (Fin 2) 1)

/-- A map between spaces with at most one point is a weak homotopy equivalence as soon as the
source is inhabited whenever the target is. -/
lemma weq_of_subsingleton {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [Subsingleton A] [Subsingleton B] (f : C(A, B)) (g : B → A) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (TopCat.ofHom f)) := by
  have : Subsingleton (TopCat.toDeltaGenerated.obj (TopCat.of A)) := ‹Subsingleton A›
  have : Subsingleton (TopCat.toDeltaGenerated.obj (TopCat.of B)) := ‹Subsingleton B›
  refine ⟨⟨fun a b _ => ?_, fun b => ?_⟩, fun n x => ⟨fun a b _ => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact congrArg _ (Subsingleton.elim a b)
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk (g b), congrArg ZerothHomotopy.mk (Subsingleton.elim _ b)⟩
  · induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))
  · induction b using Quotient.inductionOn
    exact ⟨Quotient.mk _ GenLoop.const, congrArg _ (Subtype.ext (Subsingleton.elim _ _))⟩

/-- Simplices of the walking arrow are determined by their vertices. -/
lemma walkingArrow_ext {n : ℕ} {a b : walkingArrow _⦋n⦌}
    (h : ∀ i, (a : ComposableArrows (Fin 2) n).obj i = (b : ComposableArrows (Fin 2) n).obj i) :
    a = b :=
  ComposableArrows.ext h (fun _ _ => Subsingleton.elim _ _)

/-- A homotopy fibre over a point of a map to a discrete space that is injective has at most
one point. -/
lemma subsingleton_homotopyPullback {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    [DiscreteTopology Z] (f : C(A, Z)) (z : Z) (hf : Function.Injective f) :
    Subsingleton (ContinuousMap.HomotopyPullback f (ContinuousMap.const PUnit.{1} z)) := by
  refine ⟨fun ⟨⟨γ, a, u⟩, h0, h1⟩ ⟨⟨γ', a', u'⟩, h0', h1'⟩ => ?_⟩
  have hc (t : I) := PreconnectedSpace.constant inferInstance γ.continuous (x := t) (y := 1)
  have hc' (t : I) := PreconnectedSpace.constant inferInstance γ'.continuous (x := t) (y := 1)
  have ha : a = a' := hf ((h0.symm.trans ((hc 0).trans h1)).trans
    (h0'.symm.trans ((hc' 0).trans h1')).symm)
  subst ha
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
    ((hc t).trans h1).trans ((hc' t).trans h1').symm) (Prod.ext rfl (Subsingleton.elim _ _)))

/-- Mapping spaces of the walking arrow have at most one point. -/
instance (x y : walkingArrow _⦋0⦌) : Subsingleton (walkingArrow.maps x y) :=
  subsingleton_homotopyPullback _ _ fun f f' h => walkingArrow_ext fun i => by
    fin_cases i
    · exact congrArg (fun a : ComposableArrows (Fin 2) 0 => a.obj 0) (congrArg Prod.fst h)
    · exact congrArg (fun a : ComposableArrows (Fin 2) 0 => a.obj 0) (congrArg Prod.snd h)

/-- `P(x, α)` of the walking arrow has at most one point. -/
instance (x : walkingArrow _⦋0⦌) (α : walkingArrow _⦋1⦌) :
    Subsingleton (walkingArrow.CompSpace x α) :=
  subsingleton_homotopyPullback _ _ fun s s' h => walkingArrow_ext fun i => by
    fin_cases i
    · exact congrArg (fun a : ComposableArrows (Fin 2) 0 => a.obj 0) (congrArg Prod.fst h)
    · exact congrArg (fun a : ComposableArrows (Fin 2) 1 => a.obj 0) (congrArg Prod.snd h)
    · exact congrArg (fun a : ComposableArrows (Fin 2) 1 => a.obj 1) (congrArg Prod.snd h)

/-- Mapping spaces of the point have at most one point. -/
instance (x y : pt _⦋0⦌) : Subsingleton (pt.maps x y) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ =>
    Subsingleton.elim (α := PUnit.{1} × PUnit.{1}) _ _) (Prod.ext rfl rfl))⟩

/-- `P(x, α)` of the point has at most one point. -/
instance (x : pt _⦋0⦌) (α : pt _⦋1⦌) : Subsingleton (pt.CompSpace x α) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ =>
    Subsingleton.elim (α := PUnit.{1} × PUnit.{1}) _ _) (Prod.ext rfl rfl))⟩

end CartesianSanity

open CartesianSanity

namespace CategoryTheory.SimplicialObject

/-- Over the point, every degenerate edge `s₀ v : v → v` of the walking arrow is Cartesian
(an identity is an isomorphism): for each `x`, `P(x, s₀ v)` and the homotopy pullback are both
the one-point space when `x ≤ v` and both empty otherwise. -/
theorem isCartesian_σ_toPt (v : walkingArrow _⦋0⦌) :
    IsCartesian toPt (walkingArrow.σ 0 v) := by
  intro x
  refine weq_of_subsingleton _ fun q => ?_
  obtain ⟨⟨γ, f, u⟩, h0, h1⟩ := q.1.2.1
  have hc := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  have e := h0.symm.trans (hc.trans h1)
  have e0 : (f : ComposableArrows (Fin 2) 1).obj 0 = (x : ComposableArrows (Fin 2) 0).obj 0 :=
    congrArg (fun a : ComposableArrows (Fin 2) 0 => a.obj 0) (congrArg _root_.Prod.fst e)
  have e1 : (f : ComposableArrows (Fin 2) 1).obj 1 = (v : ComposableArrows (Fin 2) 0).obj 0 :=
    congrArg (fun a : ComposableArrows (Fin 2) 0 => a.obj 0) (congrArg _root_.Prod.snd e)
  have hle := leOfHom ((f : ComposableArrows (Fin 2) 1).map
    (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [e0, e1] at hle
  let s : walkingArrow _⦋2⦌ := (ComposableArrows.mk₂ (homOfLE hle) (𝟙 _) :
    ComposableArrows (Fin 2) 2)
  refine ⟨⟨ContinuousMap.const I (x, walkingArrow.σ 0 v), s, PUnit.unit⟩, ?_, rfl⟩
  refine Prod.ext (walkingArrow_ext fun i => ?_) (walkingArrow_ext fun i => ?_) <;>
    fin_cases i <;> rfl

/-- Over the point, the edge `0 → 1` of the walking arrow is not Cartesian (Cartesian edges over
a point are the isomorphisms): at `x = 1`, `Maps(1, 0)` is empty while `Maps(1, 1)` is not. -/
theorem not_isCartesian_arrowEdge : ¬ IsCartesian toPt arrowEdge := by
  intro h
  let x := walkingArrow.δ 0 arrowEdge
  let c : pt.CompSpace (toPt.app _ x) (toPt.app _ arrowEdge) :=
    ⟨(ContinuousMap.const I (PUnit.unit, PUnit.unit), PUnit.unit, PUnit.unit), rfl, rfl⟩
  let m := CompSpace.comp (toPt.app _ x) (toPt.app _ arrowEdge)
    (toPt.app _ (walkingArrow.δ 0 arrowEdge)) rfl c
  let t : ContinuousMap.HomotopyPullback (mapsMap toPt x (walkingArrow.δ 0 arrowEdge))
      (CompSpace.comp (toPt.app _ x) (toPt.app _ arrowEdge)
        (toPt.app _ (walkingArrow.δ 0 arrowEdge)) rfl) :=
    ⟨(ContinuousMap.const I m, idPt walkingArrow x, c), rfl, rfl⟩
  obtain ⟨q, -⟩ :=
    (h x).1.2 (ZerothHomotopy.mk (X := TopCat.toDeltaGenerated.obj (TopCat.of _)) t)
  obtain ⟨⟨⟨γ, s, u⟩, h0, h1⟩, -⟩ := ZerothHomotopy.mk_surjective q
  have hc := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at hc
  obtain ⟨hv, he⟩ := Prod.mk.inj hc
  have a0 := congrArg (fun F : ComposableArrows (Fin 2) 0 => F.obj 0) hv
  have a1 := congrArg (fun F : ComposableArrows (Fin 2) 1 => F.obj 0) he
  change (s : ComposableArrows (Fin 2) 2).obj 0 = 1 at a0
  change (s : ComposableArrows (Fin 2) 2).obj 1 = 0 at a1
  have hle :=
    leOfHom ((s : ComposableArrows (Fin 2) 2).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
  rw [a0, a1] at hle
  exact absurd hle (by decide)

end CategoryTheory.SimplicialObject

namespace CartesianSanity

/-- A homotopy pullback of spaces without paths has no paths. -/
lemma eq_of_joined_homotopyPullback {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {p : C(B, A)} {q : C(C, A)} (hA : ∀ a a' : A, Joined a a' → a = a')
    (hB : ∀ b b' : B, Joined b b' → b = b') (hC : ∀ c c' : C, Joined c c' → c = c')
    (v w : ContinuousMap.HomotopyPullback p q) (h : Joined v w) : v = w :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun t => hA _ _ (h.map (f := fun z => z.1.1 t)
      ((continuous_eval_const t).comp (continuous_fst.comp continuous_subtype_val))))
    (Prod.ext (hB _ _ (h.map (f := fun z => z.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
    (hC _ _ (h.map (f := fun z => z.1.2.2)
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))))

end CartesianSanity

namespace CategoryTheory.SimplicialObject

open CartesianSanity

/-- Over the identity every edge of an ordinary category is Cartesian. -/
theorem isCartesian_id_of_discrete (X : SimplicialObject TopCat.{u})
    [∀ n, DiscreteTopology (X.obj n)] (α : X _⦋1⦌) : IsCartesian (𝟙 X) α := fun x => by
  have hX {n : SimplexCategoryᵒᵖ} (a b : X.obj n) (h : Joined a b) : a = b :=
    eq_of_joined_discrete h
  have hmaps {a b : X _⦋0⦌} : ∀ v w : X.maps a b, Joined v w → v = w :=
    eq_of_joined_homotopyPullback (fun _ _ h => Prod.ext (hX _ _ (h.map continuous_fst))
      (hX _ _ (h.map continuous_snd))) hX fun _ _ _ => Subsingleton.elim _ _
  have hcomp {a : X _⦋0⦌} {β : X _⦋1⦌} : ∀ v w : X.CompSpace a β, Joined v w → v = w :=
    eq_of_joined_homotopyPullback (fun _ _ h => Prod.ext (hX _ _ (h.map continuous_fst))
      (hX _ _ (h.map continuous_snd))) hX fun _ _ _ => Subsingleton.elim _ _
  refine DeltaGenerated.weakHomotopyEquivalences_of_bijective _
    (TopCat.eq_of_joined_toDeltaGenerated (eq_of_joined_homotopyPullback hmaps hmaps hcomp))
    ⟨fun p q h => ?_, fun w => ?_⟩
  · exact congrArg (fun z => z.1.2.2) h
  · obtain ⟨⟨γ, a, b⟩, h0, h1⟩ := w
    refine ⟨b, ?_⟩
    have hI : ∀ t, γ t = γ 1 := fun t => hmaps _ _ ⟨(pathToOne t).map γ.continuous⟩
    have ha : a = CompSpace.comp x α _ rfl b := (h0.symm.trans (hI 0)).trans h1
    subst ha
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ((hI t).trans h1).symm)
      (Prod.ext rfl rfl))

end CategoryTheory.SimplicialObject
