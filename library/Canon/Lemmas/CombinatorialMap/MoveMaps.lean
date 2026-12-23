import Canon.Lemmas.CombinatorialMap.SmallMaps

/-!
# Small maps joined by moves

Cell decompositions of the sphere with few darts, given by tables, that differ from the maps
of `SmallMaps` by one edge or one vertex: two vertices joined by two or by four edges, the
theta graph with one edge cut in two, a path with three vertices, and two maps that are not
connected.
-/

namespace CombinatorialMapB

/-- Two vertices joined by two edges on the sphere, with two faces of two sides each. Darts
`0, 1` are at the vertex `0`, darts `2, 3` at the vertex `1`, and `flip` adds `2`; the faces
have darts `{0, 3}` and `{1, 2}`. -/
def bigonSphere : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
  ofTables ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    ![0, 0, 1, 1] ![0, 1, 0, 1] ![0, 1, 1, 0] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Two vertices joined by four edges on the sphere, with four faces of two sides each. Darts
`0, 1, 2, 3` are at the vertex `0`, darts `4, 5, 6, 7` at the vertex `1`, and `flip` adds `4`;
the faces have darts `{0, 5}`, `{1, 6}`, `{2, 7}` and `{3, 4}`. -/
def quadSphere : CombinatorialMapB (Fin 8) (Fin 2) (Fin 4) (Fin 4) :=
  ofTables ⟨![1, 2, 3, 0, 7, 4, 5, 6], ![3, 0, 1, 2, 5, 6, 7, 4], by decide, by decide⟩
    ⟨![4, 5, 6, 7, 0, 1, 2, 3], ![4, 5, 6, 7, 0, 1, 2, 3], by decide, by decide⟩
    ![0, 0, 0, 0, 1, 1, 1, 1] ![0, 1, 2, 3, 0, 1, 2, 3] ![0, 1, 2, 3, 3, 0, 1, 2] 8
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The theta graph on the sphere with a new vertex in the middle of the edge `2`: three
vertices, four edges and three faces. The darts `0, …, 5` are those of `thetaSphere`; the darts
`6, 7` are at the new vertex, `6` on the edge of `2` and `7` on the edge of `5`. The faces have
darts `{0, 4}`, `{1, 5, 6}` and `{2, 7, 3}`. -/
def subdividedThetaSphere : CombinatorialMapB (Fin 8) (Fin 3) (Fin 4) (Fin 3) :=
  ofTables ⟨![1, 2, 0, 5, 3, 4, 7, 6], ![2, 0, 1, 4, 5, 3, 7, 6], by decide, by decide⟩
    ⟨![3, 4, 6, 0, 1, 7, 2, 5], ![3, 4, 6, 0, 1, 7, 2, 5], by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1, 2, 2] ![0, 1, 2, 0, 1, 3, 2, 3] ![0, 1, 2, 2, 0, 1, 1, 2] 8
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A path with three vertices on the sphere: two edges and one face. The dart `0` is at the
first vertex, the darts `1, 2` at the middle vertex and the dart `3` at the last vertex; `flip`
exchanges `0, 1` and `2, 3`. -/
def pathSphere : CombinatorialMapB (Fin 4) (Fin 3) (Fin 2) (Fin 1) :=
  ofTables ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ![0, 1, 1, 2] ![0, 0, 1, 1] ![0, 0, 0, 0] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Two loops on two spheres: two vertices with two darts each, two edges and four faces. -/
def twoLoopSpheres : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 4) :=
  ofTables ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ![0, 0, 1, 1] ![0, 0, 1, 1] ![0, 1, 2, 3] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The map without darts: no vertex, no edge and no face. -/
def emptyMap : CombinatorialMapB (Fin 0) (Fin 0) (Fin 0) (Fin 0) :=
  ofTables 1 1 Fin.elim0 Fin.elim0 Fin.elim0 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end CombinatorialMapB
