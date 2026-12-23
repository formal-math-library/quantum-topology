/-
Endomorphisms of an empty smoothing that begin with the birth of a circle.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.ClosedSurfaces
import Canon.Lemmas.BarNatan.MarkedComponent.Disks

/-!
# Closed surfaces that begin with the birth of a circle

Every endomorphism of an empty smoothing in `BarNatan.Cob3l 0` is a multiple of the identity plus a
morphism that begins with the birth of a circle.  So an additive functor to `BarNatan.Cob3l 0` is
bijective on the endomorphisms of an object over an empty smoothing as soon as it is bijective on
the morphisms to this object from an object over a circle and there are a birth of the circle, a
death that cancels it to `0` and a morphism that follows the birth to give twice the identity.

## Main results

* `BarNatan.Cob3l.exists_eq_zsmul_id_add`: the endomorphisms of an empty smoothing.
* `BarNatan.Cob3l.exists_of_zsmul_id_add_eq_zero`: the relations between them.
* `BarNatan.Cob3l.bijective_map_end`: the functors.
-/

open CategoryTheory

noncomputable section

namespace BarNatan.Cob3l

open Cobordism

variable (O : Smoothing 0)

/-- The disk with `g` handles from a circle to an empty smoothing. -/
def handleDisk (g : ℕ) : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O :=
  Cob3l.homMk (gather {circleOf (newPort O O (0 : Fin 1))} g)

variable {O} [IsEmpty O.Loop]

theorem id_eq_closedOnly : 𝟙 (Cob3l.of O) = Cob3l.homMk (closedOnly O O 0) :=
  congrArg Cob3l.homMk (eq_closedOnly (Cobordism.id O))

theorem disksOn_comp_handleDisk (g : ℕ) :
    Cob3l.homMk (disksOn O fun _ : Fin 1 => 0) ≫ handleDisk O g =
      Cob3l.homMk (closedOnly O O {g}) :=
  (homMk_comp _ _).trans
    (congrArg Cob3l.homMk (disksOn_comp_gather (Finset.mem_singleton_self _) g))

/-- The disk without handles. -/
theorem handleDisk_zero : handleDisk O 0 = Cob3l.homMk (gather ∅ 0) := by
  refine congrArg Cob3l.homMk (ext' (fun x y => ?_) (fun x => ?_) rfl)
  · have h := (circleOf_eq_new x).trans (circleOf_eq_new y).symm
    rw [gather_rel, gather_rel]
    exact iff_of_true (.inl h) (.inl h)
  · rw [gather_genus, gather_genus, ite_self, ite_self]

/-- The disks with handles span the morphisms from a circle to an empty smoothing. -/
theorem exists_eq_sum_handleDisk (y : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O) :
    ∃ c : ℕ →₀ ℤ, y = c.sum fun g n => n • handleDisk O g := by
  have h1 : gathered (circleOf (newPort O O (0 : Fin 1))) ≤
      Submodule.span ℤ (Set.range (handleDisk O)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨p.2, congrArg (fun s => Cob3l.homMk (gather s p.2)) ?_⟩
    refine (Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_insert_self _ _, fun x _ => ?_⟩).symm
    induction x using Quotient.inductionOn with
    | h x => exact circleOf_eq_new x
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (h1 ((gathered_eq_top _).symm ▸ Submodule.mem_top : y ∈ gathered _))
  exact ⟨c, hc.symm⟩

/-- **The endomorphisms of an empty smoothing** are the multiples of the identity plus morphisms
that begin with the birth of a circle. -/
theorem exists_eq_zsmul_id_add (f : Cob3l.of O ⟶ Cob3l.of O) :
    ∃ (n : ℤ) (y : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O),
      f = n • 𝟙 _ + Cob3l.homMk (disksOn O fun _ => 0) ≫ y := by
  obtain ⟨n, z, hz, rfl⟩ := Submodule.mem_span_insert.1 (mem_span_closedSurfaces f)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  refine ⟨n, c.sum fun g n => n • handleDisk O g, ?_⟩
  simp only [Finsupp.sum, Preadditive.comp_sum, Preadditive.comp_zsmul, disksOn_comp_handleDisk,
    id_eq_closedOnly]

/-- **The relations between the endomorphisms of an empty smoothing** come from spheres, from tori
and from multiples of two. -/
theorem exists_of_zsmul_id_add_eq_zero {n : ℤ} {y : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O}
    (h : n • 𝟙 _ + Cob3l.homMk (disksOn O fun _ => 0) ≫ y = 0) :
    ∃ (a b : ℤ) (z : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O), n + 2 * b = 0 ∧
      y = a • handleDisk O 0 + b • handleDisk O 1 + (2 : ℤ) • z := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_handleDisk y
  have hc : ∀ {A : Type} [AddCommGroup A] (v : ℕ → A), (c.sum fun g n => n • v g) =
      c 0 • v 0 + (c 1 • v 1 + ((c.erase 0).erase 1).sum fun g n => n • v g) := fun v => by
    rw [← Finsupp.add_sum_erase' c 0 _ fun i => zero_smul ℤ (v i),
      ← Finsupp.add_sum_erase' (c.erase 0) 1 _ fun i => zero_smul ℤ (v i),
      Finsupp.erase_ne one_ne_zero]
  have h1 : (n + 2 * c 1) • Cob3l.homMk (closedOnly O O 0) +
      ((c.erase 0).erase 1).sum (fun g n => n • Cob3l.homMk (closedOnly O O {g})) = 0 := by
    have h2 : Cob3l.homMk (disksOn O fun _ => 0) ≫ (c.sum fun g n => n • handleDisk O g) =
        c.sum fun g n => n • Cob3l.homMk (closedOnly O O {g}) := by
      simp only [Finsupp.sum, Preadditive.comp_sum, Preadditive.comp_zsmul, disksOn_comp_handleDisk]
    have h3 : Cob3l.homMk (closedOnly O O {0}) = 0 :=
      homMk_eq_zero_of_sphere _ (Multiset.mem_singleton_self 0)
    have h4 : Cob3l.homMk (closedOnly O O {1}) = (2 : ℤ) • Cob3l.homMk (closedOnly O O 0) :=
      (homMk_addClosed_one _).trans (two_zsmul _).symm
    rw [← h, h2, hc, h3, h4, id_eq_closedOnly]
    module
  obtain ⟨h2, h3⟩ := eq_zero_of_closedSurfaces _ _
    ((Finsupp.erase_ne zero_ne_one).trans Finsupp.erase_same) Finsupp.erase_same h1
  refine ⟨c 0, c 1, ((c.erase 0).erase 1).sum fun g n => (n / 2) • handleDisk O g, h2, ?_⟩
  rw [hc, add_assoc, Finsupp.smul_sum]
  congr 2
  refine Finsupp.sum_congr fun g _ => ?_
  rw [smul_smul, Int.mul_ediv_cancel' (h3 g).2.two_dvd]

/-- **Functors on the endomorphisms of an object over an empty smoothing**: let `b` be a morphism
over the birth of a circle and `d` one over its death, such that `b` and `d` cancel to `0`, and let
`b` and `t` compose to twice the identity.  If all endomorphisms of the object `E` are multiples of
the identity plus morphisms that begin with `b`, and the functor is bijective on the morphisms from
the object `U` over the circle to `E`, then it is bijective on the endomorphisms of `E`. -/
theorem bijective_map_end {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] (F : 𝒜 ⥤ Cob3l 0)
    [F.Additive] {E U : 𝒜} (e : F.obj E ≅ Cob3l.of O) (u : F.obj U ≅ Cob3l.of (O.addLoops 1))
    {b : E ⟶ U} (hb : F.map b ≫ u.hom = e.hom ≫ Cob3l.homMk (gather ∅ 0))
    {d : U ⟶ E} (hd : F.map d ≫ e.hom = u.hom ≫ Cob3l.homMk (gather ∅ 0)) (hbd : b ≫ d = 0)
    {t : U ⟶ E} (ht : b ≫ t = (2 : ℤ) • 𝟙 E)
    (hE : ∀ x : E ⟶ E, ∃ (n : ℤ) (y : U ⟶ E), x = n • 𝟙 E + b ≫ y)
    (hF : Function.Bijective (F.map : (U ⟶ E) → _)) :
    Function.Bijective (F.map : (E ⟶ E) → _) := by
  rw [← disksOn_eq_gather] at hb
  rw [← handleDisk_zero] at hd
  have hb' : F.map b = e.hom ≫ Cob3l.homMk (disksOn O fun _ => 0) ≫ u.inv := by
    rw [← Category.assoc, ← hb, Category.assoc, u.hom_inv_id, Category.comp_id]
  have hlift : ∀ f : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O, ∃ y : U ⟶ E,
      F.map y = u.hom ≫ f ≫ e.inv := fun f => hF.2 _
  constructor
  · have key : ∀ (n : ℤ) (y : U ⟶ E), F.map (n • 𝟙 E + b ≫ y) = 0 → ∃ (a c : ℤ) (z : U ⟶ E),
        n + 2 * c = 0 ∧ F.map y = a • F.map d + c • (u.hom ≫ handleDisk O 1 ≫ e.inv) +
          (2 : ℤ) • F.map z := fun n y h => by
      obtain ⟨a, c, z, h1, h2⟩ := exists_of_zsmul_id_add_eq_zero (n := n)
        (y := u.inv ≫ F.map y ≫ e.hom) (by
          have h3 := congrArg (e.inv ≫ · ≫ e.hom) h
          simpa [hb'] using h3)
      obtain ⟨z', hz'⟩ := hlift z
      refine ⟨a, c, z', h1, ?_⟩
      have h3 : F.map y = u.hom ≫ (u.inv ≫ F.map y ≫ e.hom) ≫ e.inv := by simp
      have h4 : F.map d = u.hom ≫ handleDisk O 0 ≫ e.inv := by
        rw [← Category.assoc, ← hd, Category.assoc, e.hom_inv_id, Category.comp_id]
      rw [h3, h2, h4, hz']
      simp
    refine (injective_iff_map_eq_zero F.mapAddHom).2 fun x hx => ?_
    replace hx : F.map x = 0 := hx
    obtain ⟨n, y, hxy⟩ := hE x
    obtain ⟨a, c, z, h1, h2⟩ := key n y (hxy ▸ hx)
    obtain ⟨a', c', z', h1', h2'⟩ := key (-2) t
      (by rw [ht, neg_smul, neg_add_cancel, F.map_zero])
    obtain rfl : c' = 1 := by omega
    have h3 : y = c • t + (a - c * a') • d + (2 : ℤ) • (z - c • z') := hF.1 (by
      simp only [F.map_add, F.map_sub, F.map_zsmul, h2, h2']
      module)
    have h4 : x = (2 : ℤ) • (b ≫ (z - c • z')) := by
      rw [hxy, h3]
      simp only [Preadditive.comp_add, Preadditive.comp_zsmul, ht, hbd, smul_zero, add_zero,
        smul_smul, ← add_assoc, ← add_smul]
      rw [mul_comm c, h1, zero_smul, zero_add]
    set w := b ≫ (z - c • z')
    -- twice the identity factors through the circle, where there is no torsion
    have h5 : (2 : ℤ) • (u.inv ≫ F.map (t ≫ w) ≫ e.hom) = 0 := by
      rw [← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp, ← F.map_zsmul,
        ← Preadditive.comp_zsmul, ← h4, F.map_comp, hx]
      simp
    have h6 := ((gatherBasis (circleOf (newPort O O (0 : Fin 1)))).smul_eq_zero.1 h5).resolve_left
      two_ne_zero
    have h7 : t ≫ w = 0 := hF.1 (by simpa using congrArg (u.hom ≫ · ≫ e.inv) h6)
    rw [h4, ← Category.id_comp w, ← Preadditive.zsmul_comp, ← ht, Category.assoc, h7,
      Limits.comp_zero]
  · intro g
    obtain ⟨n, f, hf⟩ := exists_eq_zsmul_id_add (e.inv ≫ g ≫ e.hom)
    obtain ⟨y, hy⟩ := hlift f
    refine ⟨n • 𝟙 E + b ≫ y, ?_⟩
    have h1 : g = e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv := by simp
    rw [h1, hf, F.map_add, F.map_zsmul, F.map_comp, hy, hb', F.map_id]
    simp

end BarNatan.Cob3l
