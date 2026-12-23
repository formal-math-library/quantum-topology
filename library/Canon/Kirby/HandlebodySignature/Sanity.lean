/-
Tests for the signature of relative 2-handlebodies.
-/
import Canon.Kirby.HandlebodyGenerators
import Canon.Kirby.HandlebodySignature
import Canon.Lemmas.Kirby.ArcSignature
import Canon.Lemmas.Kirby.FullTwistSignature
import Canon.Lemmas.Kirby.IdentityCharges
import Canon.Lemmas.Kirby.SignatureBoundary
import Canon.Lemmas.Kirby.SignatureTensor

/-!
# Tests for the signature of relative 2-handlebodies

Identities have signature zero, the handlebodies of framed unknots have signature the sign of the
framing, adding up under composition, so the front boundary does not determine the signature.  Unknots
that link one another are not counted one by one: the linking numbers off the diagonal enter, so
`n` unknots of framing `1`, any two linking once, have signature one and not `n`.  In every
genus a blow-up inside any diagram moves the signature by exactly its sign and a trade of a dotted
unknot for an undotted circle keeps it; boundary connected sum adds signatures.  Open arcs,
whichever boundary they end on, and handles cancelled by dotted unknots are not counted, and an
indefinite form counts with signs.
-/

noncomputable section

namespace Kirby.HandlebodySignatureTests

open CategoryTheory MonoidalCategory KirbyTangleCat HandlebodyCat KirbyDiagram

/-- Identity diagrams have no crossings, so all values of their charges vanish. -/
theorem charges_idDiagram {V S : Type*} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S) :
    ∀ (g : ℕ) (X Y : List V) (s : S), charges β (idDiagram g) X Y s → s = 0
  | 0, _, _, _, h => h.2.2
  | g + 1, _, _, _, h => by
    obtain ⟨X₁, X₂, Y₁, Y₂, s₁, _, rfl, rfl, rfl, h₁, Z, _, _, rfl,
      ⟨_, _, _, _, _, _, -, -, rfl, ⟨-, -, rfl⟩, -, -, rfl⟩,
      _, _, _, _, _, _, -, -, rfl, ⟨W, _, _, rfl,
        ⟨_, _, _, _, _, _, -, -, rfl, ⟨-, -, rfl⟩, -, -, -, rfl⟩,
        _, _, _, _, _, _, -, -, rfl, ⟨-, -, rfl⟩, -, -, rfl⟩, -, -, rfl⟩ := h
    simp [charges_idDiagram β g _ _ _ h₁]

/-- The identity of every genus has signature zero. -/
theorem signature_id (X : HandlebodyCat) : signature (𝟙 X) = 0 := by
  rw [signature_ofTangle (D := idDiagram X.genus) rfl,
    signature_eq_of_exists_iff _ (0 : LinearMap.BilinForm ℝ ℝ) ⊥ fun N P => ?_]
  · exact sub_eq_zero.2 (congrArg (fun B => (posIndex B ⊥ : ℤ)) (by ext; simp))
  constructor
  · rintro ⟨G, h, hP⟩
    obtain rfl := charges_idDiagram _ _ _ _ _ h
    exact ⟨0, fun _ => rfl, by convert hP; ext; rfl⟩
  · rintro ⟨z, -, hP⟩
    exact ⟨0, (charges_iff_exists _ _ _ _).2 ⟨0, fun _ => Submodule.zero_mem _,
      congrArg columns (funext fun _ => (map_zero _).symm),
      congrArg columns (funext fun _ => (map_zero _).symm), by ext; simp⟩,
      by convert hP; ext; rfl⟩

/-- The handlebody of a closed diagram has that diagram's signature. -/
theorem signature_closed (T : KirbyDiagram 0 0) :
    signature (ofDiagram (g := 0) (h := 0) T) = T.signature :=
  signature_ofTangle (W := ofDiagram (g := 0) (h := 0) T)
    ((Category.id_comp _).trans (Category.comp_id _))

/-- Parallel strands from no ends. -/
theorem signature_empty : (KirbyDiagram.id 0).signature = 0 :=
  (signature_ofTangle (W := 𝟙 (HandlebodyCat.mk 0)) rfl).symm.trans (signature_id _)

/-- An unknot of framing one gives signature one. -/
theorem signature_framing_one :
    signature (ofDiagram (g := 0) (h := 0) (framedUnknot true)) = 1 := by
  have h := signature_fill_framedUnknot Context.hole true
  simp only [Context.fill, signature_empty, if_true, zero_add] at h
  rw [signature_closed, h]

/-- An unknot of framing minus one gives signature minus one. -/
theorem signature_framing_neg_one :
    signature (ofDiagram (g := 0) (h := 0) (framedUnknot false)) = -1 := by
  have h := signature_fill_framedUnknot Context.hole false
  simp only [Context.fill, signature_empty, zero_add] at h
  rw [signature_closed, h]
  simp

/-- Two unknots of framing one give signature two. -/
theorem signature_framing_twice :
    signature (ofDiagram (g := 0) (h := 0) (framedUnknot true) ≫
      ofDiagram (g := 0) (h := 0) (framedUnknot true)) = 2 := by
  have h₁ := signature_fill_framedUnknot (.compBelow (framedUnknot true) Context.hole) true
  have h₂ := signature_fill_framedUnknot (.compAbove Context.hole (KirbyDiagram.id 0)) true
  simp only [Context.fill, if_true, (TwoDeformation.id_comp (KirbyDiagram.id 0)).signature_eq,
    signature_empty] at h₁ h₂
  rw [signature_ofTangle (W := ofDiagram (g := 0) (h := 0) (framedUnknot true) ≫
    ofDiagram (g := 0) (h := 0) (framedUnknot true))
    (D := (framedUnknot true).comp (framedUnknot true)), h₁, h₂]
  · norm_num
  rw [tangle_comp, homMk_comp]
  exact congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
    ((Category.id_comp _).trans (Category.comp_id _))

/-- Unknots of framing `±1`, any two linking once, have signature `±1` whatever their number: the
linking numbers off the diagonal are counted, so the signature is neither the sum of the framings
nor the number of the signs. -/
theorem signature_linked_unknots (p : Bool) (n : ℕ) :
    signature (ofDiagram (g := 0) (h := 0) ((nestedCup (n + 1)).comp
      (((bundleKink p (n + 1)).tensor (KirbyDiagram.id (n + 1))).comp (nestedCap (n + 1))))) =
      if p then 1 else -1 := by
  rw [signature_closed, signature_closed_bundleKink]

/-- Three such unknots of framing one have signature one, not three. -/
theorem signature_linked_three :
    signature (ofDiagram (g := 0) (h := 0) ((nestedCup 3).comp
      (((bundleKink true 3).tensor (KirbyDiagram.id 3)).comp (nestedCap 3)))) = 1 :=
  signature_linked_unknots true 2

/-- In a closed diagram, trading a dotted unknot for an undotted circle around the same strands
keeps the signature. -/
theorem signature_trade {n : ℕ} (T : Context n n 0 0) :
    signature (ofDiagram (g := 0) (h := 0) (T.fill (ring n))) =
      signature (ofDiagram (g := 0) (h := 0) (T.fill (meridianCircle n))) := by
  rw [signature_closed, signature_closed]
  exact (signature_fill_trade T).symm

/-- Adding a 2-handle along a separate unknot of framing `±1`, anywhere in any diagram of any
genus, changes the signature by exactly that sign. -/
theorem signature_blowUp {X Y : HandlebodyCat} {W W' : X ⟶ Y} (p : Bool)
    (T : Context 0 0 (2 * X.genus) (2 * Y.genus))
    (hW : tangle W = homMk (T.fill (KirbyDiagram.id 0)))
    (hW' : tangle W' = homMk (T.fill (framedUnknot p))) :
    signature W' = signature W + if p then 1 else -1 := by
  rw [signature_ofTangle hW, signature_ofTangle hW']
  exact signature_fill_framedUnknot T p

/-- Replacing a dotted unknot by an undotted circle, anywhere in any diagram of any genus, keeps
the signature. -/
theorem signature_trade_genus {X Y : HandlebodyCat} {W W' : X ⟶ Y} {n : ℕ}
    (T : Context n n (2 * X.genus) (2 * Y.genus)) (hW : tangle W = homMk (T.fill (ring n)))
    (hW' : tangle W' = homMk (T.fill (meridianCircle n))) : signature W = signature W' := by
  rw [signature_ofTangle hW, signature_ofTangle hW']
  exact (signature_fill_trade T).symm

/-- Boundary connected sum adds signatures. -/
theorem signature_add {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y) (W' : X' ⟶ Y') :
    signature (W ⊗ₘ W') = signature W + signature W' :=
  signature_tensorHom W W'

/-- Any handlebody whatever, with a separate unknot of framing `±1` beside it, has signature
moved by `±1`. -/
theorem signature_beside_framedUnknot {X Y : HandlebodyCat} (W : X ⟶ Y) :
    signature (W ⊗ₘ ofDiagram (g := 0) (h := 0) (framedUnknot true)) = signature W + 1 ∧
      signature (W ⊗ₘ ofDiagram (g := 0) (h := 0) (framedUnknot false)) = signature W - 1 := by
  rw [signature_tensorHom, signature_tensorHom, signature_framing_one, signature_framing_neg_one]
  exact ⟨rfl, rfl⟩

/-- A diagram all of whose closed charges have value zero has signature zero. -/
theorem signature_eq_zero {a b : ℕ} (D : KirbyDiagram a b)
    (h : ∀ N G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) G → G = 0)
    (h₀ : ∀ N, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) 0) : D.signature = 0 := by
  rw [signature_eq_of_exists_iff _ (0 : LinearMap.BilinForm ℝ ℝ) ⊥ fun N P => ?_]
  · exact sub_eq_zero.2 (congrArg (fun B => (posIndex B ⊥ : ℤ)) (by ext; simp))
  constructor
  · rintro ⟨G, hG, hP⟩
    obtain rfl := h N G hG
    exact ⟨0, fun _ => rfl, by convert hP; ext; rfl⟩
  · rintro ⟨z, -, hP⟩
    exact ⟨0, h₀ N, by convert hP; ext; rfl⟩

/-- The framings of open arcs are not counted: the ribbon morphism of the solid torus, a curl
on one of its arcs, has signature zero. -/
theorem signature_ribbonHandle : signature ribbonHandle = 0 := by
  rw [signature_ofTangle (W := ribbonHandle) (D := (idDiagram 1).comp
    (((bundleKink true 1).tensor (KirbyDiagram.id 1)).comp (idDiagram 1))) rfl]
  have hc : ∀ N : ℕ, (columns (a := 2 * 1) fun (_ : Fin N) (_ : Fin (2 * 1)) => (0 : ℝ)) =
      [0, 0] := fun N => by simp [columns]; rfl
  refine signature_eq_zero _ (fun N G => ?_) fun N => ?_
  · rw [hc N]
    rintro ⟨Z, _, _, rfl, h₁, Z', _, _, rfl, ⟨P, Q, P', Q', _, _, e, -, rfl, hk, -, -, rfl⟩, h₂⟩
    obtain ⟨a, ea, rfl, rfl⟩ := (charges_idDiagram_one _ _ _ _).1 h₁
    obtain ⟨-, -, -, rfl⟩ := (charges_idDiagram_one _ _ _ _).1 h₂
    obtain ⟨hP, -, rfl⟩ := (charges_bundleKink _ true 1 _ _ _).1 hk
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    simp only [List.cons.injEq, List.cons_append] at e ea
    obtain rfl : p = 0 := e.1.symm.trans ea.1.symm
    simp
  · rw [hc N]
    exact ⟨[0, 0], 0, 0, (add_zero 0).symm, (charges_idDiagram_one _ _ _ _).2 ⟨0, by simp⟩,
      [0, 0], 0, 0, (add_zero 0).symm,
      ⟨[0], [0], [0], [0], 0, 0, rfl, rfl, (add_zero 0).symm,
        (charges_bundleKink _ true 1 _ _ _).2 ⟨rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      (charges_idDiagram_one _ _ _ _).2 ⟨0, by simp⟩⟩

/-- Nor is the framing of an arc that starts and ends on the source. -/
theorem signature_curledBottomArc (p : Bool) :
    signature (ofDiagram (g := 1) (h := 0)
      (((bundleKink p 1).tensor (KirbyDiagram.id 1)).comp cap)) = 0 :=
  AdditionalLemmas.HandlebodySignature.signature_curledBottomArc p

/-- Nor is the framing of an arc that starts and ends on the target. -/
theorem signature_curledTopArc (p : Bool) :
    signature (ofDiagram (g := 0) (h := 1)
      (cup.comp ((bundleKink p 1).tensor (KirbyDiagram.id 1)))) = 0 :=
  AdditionalLemmas.HandlebodySignature.signature_curledTopArc p

/-- A 2-handle that runs once over a 1-handle carries no second homology, whatever its framing. -/
theorem signature_cancelling_pair (p : Bool) :
    signature (ofDiagram (g := 0) (h := 0)
      ((cup.comp (((bundleKink p 1).comp (ring 1)).tensor (KirbyDiagram.id 1))).comp cap)) = 0 := by
  rw [signature_closed]
  have hc : ∀ N : ℕ, (columns (a := 0) fun (_ : Fin N) (_ : Fin 0) => (0 : ℝ)) = [] := fun N => by
    simp [columns]
  refine signature_eq_zero _ (fun N G => ?_) fun N => ?_
  · rw [hc N]
    rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨-, -, rfl⟩, P, Q, P', Q', _, _, -, -, rfl,
      ⟨M, _, _, rfl, hk, hM, hs, -, rfl⟩, -, -, rfl⟩, -, -, rfl⟩
    obtain ⟨-, rfl, rfl⟩ := (charges_bundleKink _ p 1 _ _ _).1 hk
    simp [hs]
  · rw [hc N]
    exact ⟨[0, 0], 0, 0, (add_zero 0).symm,
      ⟨[0, 0], 0, 0, (add_zero 0).symm, ⟨rfl, ⟨0, by simp⟩, rfl⟩,
        [0], [0], [0], [0], 0, 0, rfl, rfl, (add_zero 0).symm,
        ⟨[0], 0, 0, (add_zero 0).symm, (charges_bundleKink _ p 1 _ _ _).2 ⟨rfl, rfl, by simp⟩,
          rfl, by simp, rfl, rfl⟩, rfl, rfl, rfl⟩,
      rfl, ⟨0, by simp⟩, rfl⟩

/-- Two linked unknots of framing zero have a hyperbolic form: second homology of rank two and
signature zero. -/
theorem signature_hyperbolic :
    signature (ofDiagram (g := 0) (h := 0)
      ((cup.comp ((meridianCircle 1).tensor (KirbyDiagram.id 1))).comp cap)) = 0 := by
  have h := signature_fill_trade (Context.compAbove
    (.compBelow cup (.tensorRight (Context.hole (a := 1) (b := 1)) (KirbyDiagram.id 1))) cap)
  simp only [Context.fill] at h
  rw [signature_closed, h]
  have hc : ∀ N : ℕ, (columns (a := 0) fun (_ : Fin N) (_ : Fin 0) => (0 : ℝ)) = [] := fun N => by
    simp [columns]
  refine signature_eq_zero _ (fun N G => ?_) fun N => ?_
  · rw [hc N]
    rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨-, -, rfl⟩, P, Q, P', Q', _, _, -, -, rfl,
      ⟨-, -, -, rfl⟩, -, -, rfl⟩, -, -, rfl⟩
    simp
  · rw [hc N]
    exact ⟨[0, 0], 0, 0, (add_zero 0).symm,
      ⟨[0, 0], 0, 0, (add_zero 0).symm, ⟨rfl, ⟨0, by simp⟩, rfl⟩,
        [0], [0], [0], [0], 0, 0, rfl, rfl, (add_zero 0).symm,
        ⟨rfl, by simp, rfl, rfl⟩, rfl, rfl, rfl⟩,
      rfl, ⟨0, by simp⟩, rfl⟩

/-- The front boundary does not determine the signature. -/
theorem exists_boundary_eq_signature_ne :
    ∃ W : (HandlebodyCat.mk 0) ⟶ ⟨0⟩,
      boundaryFunctor.map W = 𝟙 _ ∧ signature W ≠ signature (𝟙 (HandlebodyCat.mk 0)) := by
  refine ⟨ofDiagram (g := 0) (h := 0) (framedUnknot true), ?_, by
    rw [signature_framing_one, signature_id]; norm_num⟩
  rw [← boundaryFunctor.map_id]
  exact (CategoryTheory.Quotient.functor_map_eq_iff boundaryRel _ _).2
    (.trans (.comp_congr (.deformation (.refl _))
      (.comp_congr (.blowUp true) (.deformation (.refl _))))
      (.deformation (.trans (.id_comp _) (.id_comp _))))

end Kirby.HandlebodySignatureTests

end
