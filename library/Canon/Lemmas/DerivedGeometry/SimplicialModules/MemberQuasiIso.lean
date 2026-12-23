import Canon.Lemmas.DerivedGeometry.SimplicialModules.TotalQuasiIso
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TupleMembers

/-!
# Total quasi-isomorphisms are detected on members

A map of simplicial module tuples that is an equality on positions is a total quasi-isomorphism
exactly when the maps it induces on members are.

## Main results

* `DerivedGeometry.ModuleTuple.single_member`: the values of a map induced on members.
* `DerivedGeometry.SimplicialModuleTuple.isTotalQuasiIso_iff_members`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace ModuleTuple

/-- A map between members that commutes with a map of tuples has the same values. -/
theorem single_member {Z W : ModuleTuple.{u} k} (i : Fin Z.index.card) (j : Fin W.index.card)
    (g : Z ⟶ W) (μ : Z.member i ⟶ W.member j) (hμ : μ.indexHom = 𝟙 _)
    (h : Z.projHom i ≫ μ = g ≫ W.projHom j) (c d : Fin 1) (n : ℤ) (x : (Z.obj i).carrier)
    (hx : x ∈ (Z.obj i).deg n) :
    (μ.maps d).single c n x hx = (g.maps j).single i n x hx := by
  obtain rfl : c = 0 := Fin.fin_one_eq_zero c
  let y := DGModule.slot (fun b => (Z.obj b).zeroHomog) i ⟨n, x, hx⟩
  have e := congrArg (fun t : Z ⟶ W.member j => (t.maps d).toFun y) h
  refine Eq.trans ?_ (e.trans (comp_projHom_maps j g d y))
  change _ = ((crossing _ _ _).negOnePow : ℤ) • (μ.maps d).toFun _
  obtain ⟨ψ, β, F⟩ := μ
  obtain rfl : β = 𝟙 _ := hμ
  have hS : fibre (FinPtd.rho.{u} Z.index.card i ≫ 𝟙 (FinPtd.of 1)) d = {i} := by
    rw [Category.comp_id]
    exact fibre_rhoHom Z i d
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine (F d).congr' fun b _ => ?_
    obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
    refine DGModule.Homog.ext ?_ ?_
    · refine Eq.trans ?_ ((Finset.sum_congr (fibre_rhoHom Z i 0) fun _ _ => rfl).trans
        (Finset.sum_singleton _ i)).symm
      simp [y, DGModule.slot]
    · exact (congrArg DGModule.Homog.val
        (Function.update_self (f := fun b : Fin 1 => (Z.obj i).zeroHomog) 0 ⟨n, x, hx⟩)).trans
          (congrArg DGModule.Homog.val (Function.update_self
            (f := fun b => (Z.obj b).zeroHomog) i ⟨n, x, hx⟩)).symm
  · rintro a ha b hb ⟨hlt, -⟩
    obtain rfl : a = i := Finset.mem_singleton.1 (hS ▸ ha)
    obtain rfl : b = a := Finset.mem_singleton.1 (hS ▸ hb)
    exact lt_irrefl _ hlt

end ModuleTuple

namespace SimplicialModuleTuple

variable {X Y : SimplicialModuleTuple k} (f : X ⟶ Y)

variable (X) in
/-- The boundary in a member is that at its position. -/
theorem boundary_member (a : Fin (X.obj.obj (op ⦋0⦌)).index.card)
    (c : Fin ((X.member a).obj.obj (op ⦋0⦌)).index.card) {n : ℤ} (x : X.TotalChain a n) (p : ℕ) :
    (show (X.member a).TotalChain c n from x).boundary p = x.boundary p := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => congrArg _ ?_) rfl
  exact ModuleTuple.single_member _ _ (X.obj.map (SimplexCategory.δ i).op)
    (X.memberMap a (SimplexCategory.δ i).op) (X.memberMap_spec a _).2.1
    (X.memberMap_spec a _).2.2 _ _ _ _ _

/-- The map induced on members has the values of the map. -/
theorem image_member {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
    {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card} (g : X.member a ⟶ Y.member b)
    (hg : X.projMember a ≫ g = f ≫ Y.projMember b)
    (hi : (g.hom.app (op ⦋0⦌)).indexHom = 𝟙 _) (c d : Fin 1) {n : ℤ} (x : X.TotalChain a n)
    (p : ℕ) : (show (X.member a).TotalChain c n from x).image g d p = x.image f b p := by
  refine ModuleTuple.single_member _ _ (f.hom.app (op ⦋p⦌)) (g.hom.app (op ⦋p⦌)) ?_
    (congrArg (fun t : X ⟶ Y.member b => t.hom.app (op ⦋p⦌)) hg) _ _ _ _ _
  rw [(X.member a).indexHom_app g, hi]
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- A map induced on members is a total quasi-isomorphism exactly when the map is one at their
positions. -/
theorem isTotalQuasiIso_member_iff {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
    {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card} (g : X.member a ⟶ Y.member b)
    (hg : X.projMember a ≫ g = f ≫ Y.projMember b)
    (hi : (g.hom.app (op ⦋0⦌)).indexHom = 𝟙 _) :
    IsTotalQuasiIso g ↔ IsTotalQuasiIsoAt f a b := by
  have key : ∀ c d : Fin 1, (∀ n : ℤ,
      (∀ y : (Y.member b).TotalChain d n, (∀ p, y.boundary p = 0) →
        ∃ x : (X.member a).TotalChain c n, (∀ p, x.boundary p = 0) ∧
          ∃ z : (Y.member b).TotalChain d (n + 1),
            ∀ p, z.boundary p = x.image g d p - y.1 p) ∧
      ∀ x : (X.member a).TotalChain c n, (∀ p, x.boundary p = 0) →
        (∃ z : (Y.member b).TotalChain d (n + 1), ∀ p, z.boundary p = x.image g d p) →
          ∃ w : (X.member a).TotalChain c (n + 1), ∀ p, w.boundary p = x.1 p) ↔
      IsTotalQuasiIsoAt f a b := fun c d => by
    have hX : ∀ {n : ℤ} (x : X.TotalChain a n) (p : ℕ),
        (show (X.member a).TotalChain c n from x).boundary p = x.boundary p :=
      fun x p => X.boundary_member a c x p
    have hY : ∀ {n : ℤ} (y : Y.TotalChain b n) (p : ℕ),
        (show (Y.member b).TotalChain d n from y).boundary p = y.boundary p :=
      fun y p => Y.boundary_member b d y p
    have hI : ∀ {n : ℤ} (x : X.TotalChain a n) (p : ℕ),
        (show (X.member a).TotalChain c n from x).image g d p = x.image f b p :=
      fun x p => image_member f g hg hi c d x p
    refine forall_congr' fun n => and_congr ⟨fun h y hy => ?_, fun h y hy => ?_⟩
      ⟨fun h x hx hz => ?_, fun h x hx hz => ?_⟩
    · obtain ⟨x, hx, z, hz⟩ := h y fun p => (hY y p).trans (hy p)
      exact ⟨x, fun p => (hX x p).symm.trans (hx p), z,
        fun p => ((hY z p).symm.trans (hz p)).trans (congrArg (· - y.1 p) (hI x p))⟩
    · obtain ⟨x, hx, z, hz⟩ := h y fun p => (hY y p).symm.trans (hy p)
      exact ⟨x, fun p => (hX x p).trans (hx p), z,
        fun p => ((hY z p).trans (hz p)).trans (congrArg (· - y.1 p) (hI x p)).symm⟩
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨w, hw⟩ := h x (fun p => (hX x p).trans (hx p))
        ⟨z, fun p => ((hY z p).trans (hz p)).trans (hI x p).symm⟩
      exact ⟨w, fun p => (hX w p).symm.trans (hw p)⟩
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨w, hw⟩ := h x (fun p => (hX x p).symm.trans (hx p))
        ⟨z, fun p => ((hY z p).symm.trans (hz p)).trans (hI x p)⟩
      exact ⟨w, fun p => (hX w p).trans (hw p)⟩
  refine ⟨fun h => (key (0 : Fin 1) (0 : Fin 1)).1 (h.2 (0 : Fin 1) (0 : Fin 1) ?val),
    fun h => ⟨?iso, fun c d _ => (key c d).2 h⟩⟩
  case iso =>
    rw [hi]
    exact IsIso.id _
  case val => exact congrFun hi (0 : Fin 1)

/-- **Total quasi-isomorphisms that fix the positions are detected on members.** -/
theorem isTotalQuasiIso_iff_members (h : (X.obj.obj (op ⦋0⦌)).index = (Y.obj.obj (op ⦋0⦌)).index)
    (hf : (f.hom.app (op ⦋0⦌)).indexHom = eqToHom h)
    (g : ∀ a, X.member a ⟶ Y.member (Fin.cast (congrArg FinPtd.card h) a))
    (hg : ∀ a, X.projMember a ≫ g a = f ≫ Y.projMember (Fin.cast (congrArg FinPtd.card h) a))
    (hi : ∀ a, ((g a).hom.app (op ⦋0⦌)).indexHom = 𝟙 _) :
    IsTotalQuasiIso f ↔ ∀ a, IsTotalQuasiIso (g a) := by
  have hval : ∀ a, (f.hom.app (op ⦋0⦌)).indexHom a =
      some (Fin.cast (congrArg FinPtd.card h) a) := fun a => by
    have key : ∀ {m m' : FinPtd.{u}} (e : m = m') (a : Fin m.card),
        (eqToHom e : m ⟶ m') a = some (Fin.cast (congrArg FinPtd.card e) a) := by
      intro m m' e a
      subst e
      rfl
    rw [hf]
    exact key h a
  refine ⟨fun hq a => (isTotalQuasiIso_member_iff f (g a) (hg a) (hi a)).2
    (hq.2 a _ (hval a)), fun hq => ⟨by rw [hf]; infer_instance, fun a b hab => ?_⟩⟩
  obtain rfl := Option.some_injective _ ((hval a).symm.trans hab)
  exact (isTotalQuasiIso_member_iff f (g a) (hg a) (hi a)).1 (hq a)

end SimplicialModuleTuple

end DerivedGeometry
